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

## 4. Independent audit of Neon's Lemma 5.1 (adjacent-root fibers) — round 10, 12:30–13:00 PT
Script: `scripts/lat2t/lemma51_audit.py` (my own; not Neon's `audit_lemma51.py`). Logs: `scripts/lat2t/logs10/`.
**What differs from Neon's audit (which I also read).** Neon took B(v₀) = A_t(v₀) ∩ S and B(u) = A_t(u) ∩ S (not the balanced sets), checked only t = 3 on O₄ and perturbed O₄, and checked the miss bound in the raw form Δ(|N_{t−1}(u)∖B(v₀)| + 2Σ(w−1)) + Σ(Δ − deg_H), never the stated 𝓜 = ΔD_u + 2d₂(u)Δ^t + Σ_{B(v₀)} ζ_yΔ, and never part (1). Lemma 2.1 (used in (2)) is about the balanced set, so the balanced set is the right object.
**Mine.** B(v₀) and B(u) are the balanced sets (θ = 1/5, η₁ ∈ {1/20, 1/10, 1/6}). d₂(u) is replaced by its actual value d₂ᵃᶜᵗ(u) = 1 − Σ_{B(u)} m_u/Δ^t. That is legitimate: the proof only uses Σ_{B(u)} m_u ≥ (1 − d₂)Δ^t, and the verified d₂ upper-bounds d₂ᵃᶜᵗ. Families: O₄, PG(2,2), PG(2,3), Petersen, C₇[1..3] (t = 3); Tutte–Coxeter, W(3), O₄, C₉[1..3] (t = 4); C₁₁[1..3] (t = 5). Plus random H-subcliques, shortcut G-edges with greedy cliques, and random dense graphs (n ≤ 40, Δ ≤ 7) with greedy t-cliques. Every check is exact (Fractions).
Checked, per (v₀, u ∈ U):
- (1) disjoint fibres, |X_w| ≤ Δ'^{t−2}; X₀ ⊂ R_{t−1}(u) and |X₀| ≤ (Δ − j_u)Δ'^{t−2}; c(x) ≤ w_u(x); |X_{≥2}| ≤ Σ_{A_{t−1}(u)}(w_u − 1) ≤ d₂ᵃᶜᵗΔ^{t−1}; |W_u∖W_good| ≤ 2(D_u/Δ^{t−1} + ζ_u + d₂ᵃᶜᵗ)Δ; |Y(u)∖B(u)| ≤ (λ_Cᵃᶜᵗ + d₂ᵃᶜᵗ + d₃ᵃᶜᵗ)Δ^{t−1}.
- (2) the implication N_{y,w} ≥ 1 ⇒ w ∈ S_u(y); v₀ ∉ S_u(y); Σ_w N_{y,w} ≤ m_u(y) ≤ w_u(y); the per-y excess inequality; misses ≤ 𝓜 (the stated 𝓜); excess ≤ Σ_{Y_both} def_u + misses, and ≤ Σ_{B(u)} def_u + 𝓜.
- (3) ‖B^{≤1}H − I‖_F² ≤ 2𝓜/Δ^{t−2} on W_good, and Neon's W⁺ form ≤ misses / min|X_w|.
**Result: 1,044,738 exact checks, 0 violations** (t = 3: 1.02M; t = 4: 13k; t = 5: 9k). I also re-derived the proof line by line (charging each miss (y,w) to a G-neighbour x of y on a w→y geodesic; c(x) ≤ 2(w_u(x) − 1) on X_{≥2}, ≤ 1 + (w_u(x) − 1) off B(v₀); distinct w give distinct x in case (c)). I agree with it. **Lemma 5.1 is ready for an independent verifier.**
**Coverage caveats.** (i) At t = 4, 5 the small families never have |X_w| ≥ ½Δ^{t−2}, so W_good = ∅ and the 2𝓜/Δ^{t−2} form is exercised only at t = 3. The W⁺ form is exercised at all t. (ii) Excess > 0 occurred in only 1 pair; the excess inequality is a two-line count. (iii) The averaged consequence (𝔼𝓜 = O(tε + ε̄')Δ^t) cites LATERAL_2T §5 and DS; I did not re-audit it here.

## 5. Lemma 5.2 (child balance, exact form) — PROVED here, audited, unverified
Setting: root v₀, B = B(v₀), f_x = f_x^{(v₀)} ∈ {±1}^U for x ∈ B. For any vertex z put Ch(z) := N_H(z) ∩ B, n_z := |Ch(z)|, g(z) := J − n_z ≥ 0, and φ(z) := Σ_{x∈Ch(z)} f_x ∈ ℤ^U. For w ∈ U use the root-w objects j_w, ζ_w, δ_w = w_w − j_w/2, m_w, s_w = J − m_w − q_w, B(w).
**Lemma 5.2.** For every w ∈ U and every z ∈ A'_t(w) (in particular z ∈ B(w)):
  (j_w − n_z) − 2(w−m)_w(z) − 2(deg_H z − n_z) ≤ φ_w(z) − 2δ_w(z) ≤ (j_w − n_z) + 2s_w(z),
hence |φ_w(z) − 2δ_w(z)| ≤ err_w(z) := ζ_wΔ + 3g(z) + 2s_w(z) + 2(w−m)_w(z).
*Proof.* φ_w(z) = 2c − n_z with c = |Ch(z) ∩ N_{t−1}(w)|, because f_x(w) = +1 iff d(w,x) = t−1. Split N_H(z) ∩ N_{t−1}(w) = (N_H(z) ∩ A_{t−1}(w)) ⊔ (N_H(z) ∩ R_{t−1}(w)), of sizes m_w(z) and r with 0 ≤ r ≤ s_w(z). The bound on r holds because R_{t−1}(w) meets neither A_{t−1}(w) nor A'_t(w), and deg_H z ≤ J. So c = m_w + r − e with 0 ≤ e := |N_H(z) ∩ N_{t−1}(w) ∖ B| ≤ deg_H z − n_z. Now substitute m_w = j_w/2 + δ_w − (w−m)_w. For the absolute form: |j_w − n_z| ≤ (J − j_w) + g ≤ ζ_wΔ + g, and deg_H z − n_z ≤ g. ∎
**Summed form.** Put Z_w := B(w) ∩ N_{t−1}(v₀). Then |Z_w| = Δ^{t−1} − D_{v₀}(w), the D of LATERAL_2T §5 with the roles of v₀ and w swapped. On Z_w:
  Σ_{z∈Z_w} g(z) ≤ J|N_{t−1}(v₀)| − e_H(N_{t−1}(v₀), B) ≤ JΔ^{t−1} − Σ_B m_{v₀} ≤ d₂(v₀)Δ^t,
  Σ_{Z_w} φ_w² ≤ 8Σ_{B(w)}δ_w² + 2Σ_{Z_w}err_w² ≤ 8K_L2ε'_w j_w²Δ^{t−1} + 8[ζ_w²Δ²|Z_w| + 9Jd₂(v₀)Δ^t + 4JK_sBε'_wΔ^t + 4J·K_Bε'_w j_wΔ^{t−1}].
So, averaged over w ∈ U and z ∈ Z_w, (φ_w(z)/Δ)² = O(ε'_w + d₂(v₀) + ζ_w²): **the children of a typical z ∈ N_{t−1}(v₀) are balanced on every non-ancestor coordinate, up to O(√(tε))·Δ.** The bound is linear, with no 2^t. The coordinates w with z ∉ Z_w total Σ_w D_{v₀}(w), which is O(tε + ε̄')jΔ^{t−1} on average (LATERAL_2T §5).
**Audit** (inside `lemma51_audit.py`: CB_up, CB_lo, CB_abs pointwise for all z ∈ B(w), and CB_sum = the first summed inequality with actual values): 138,692 pointwise z (each with three inequalities) and 12,613 sums, 0 violations.

## 6. What child balance can and cannot do (round 10 analysis)
**6.1 Single-root child balance carries no information beyond C ≈ I (OBSERVATION: exact for the averaged statement, a heuristic random model for the converse).** Average φ(z) over z ∈ T(u'), the level-(t−1) descendants of u'. Every x with u' ∈ S(x) has exactly one parent there, so the average of φ(z)/n_z is E[f_x | u' ∈ S(x)]. Balance of that average says P(w ∈ S | u' ∈ S) = ½, which is exactly C_{u'w} ≈ 0. Conversely, take any sign distribution with C ≈ I and assign the children of each z at random among the x with u' ∈ S(x). Each block of Δ children is then balanced up to √Δ per coordinate. That gives Σ_{w,z} φ_w² ≈ Δ^{t+1}, which is far below the allowed O(ε)Δ^{t+2} since 1/Δ ≤ 2ε. **So Lemma 5.2 by itself cannot beat 2^{−t}.** A gain must come from coupling the sibling structure at v₀ to the lateral structure at another root. That is what Neon's §2A does: for z ∈ B(u) ∩ N_{t−1}(v₀), the siblings of z in Y(u) are exactly the L(u)-neighbours of z. The flip (Lemma 4.1 at root u) and Lemma 5.1 (block interlacing ⇒ s_i(u) = 1 for expanders) then tie the v₀-classes of the siblings to one u-class. **So the "robust child-balance lemma" = Lemma 5.2 + Lemma 5.1(3) + flip at u.** Lemma 5.2 is now exact and audited. The missing robust piece is the expander step s_i(u) = 1 in mass-weighted form (a Davis–Kahan-type statement for B_i^{≤1} restricted to near-bipartite pieces of the projection P_δ(v₀)).
**6.2 The complementary-twin configuration (new candidate escape for Step 2; dies in the exact model).** Suppose the children of z ∈ T(u') are split between classes ≈P ∋ u' and ≈(U∖P) ∪ {u'}. Then φ(z) ≈ n_z e_{u'}, so z is balanced using only two classes, and C cannot see it (h and −h give the same hhᵀ). Neon's Step 2 assumes the distinct classes h_a are nearly orthogonal, G_h ≈ I, which excludes h' ≈ −h only by assumption. In the exact model this configuration dies by double counting. Each x' in an "≈U∖P" class has only o(Δ) parents with ancestor in P, because its parents' ancestors are S(x'). So e(P-ancestor z, ≈Q classes) = o(Δ)|≈Q|. Balance at every P-ancestor z forces this count to equal e(P-ancestor z, ≈P classes) ≈ (Δ/2)|≈P|. Symmetrically, |≈P| = o(|≈Q|) and |≈Q| = o(|≈P|), a contradiction. A robust version through the test vector a = h_P only gives μ_P = O(√ε) per class, the same as C ≈ I, because Cauchy–Schwarz loses a factor of j. **Open: a robust form of the twin-killing count.** It must use the per-x identity "ancestors of parents = S(x)" (w ≈ m ≈ |S| on B, which are L1(e) and Lemma 2.1), not quadratic forms.
**6.3 Status of the two Neon escapes after 6.1–6.2 (HEURISTIC).** Escape 2 (sign-duplicated expanders, r ≥ k²) survives everything single-root, because duplication is invisible to C and to Lemma 5.2. Escape 1 (O₄-quotient non-expanders) evades the s_i(u) = 1 step. Both must be attacked through the adjacent root u, via the mass-weighted rank r*_δ(α) of L(u) restricted to Y(u). That is the E934-18 brief.

## 7. Neon E934-18 (peer, 13:11 PT) and my assessment — WORKING NOTE
Full report: `NEON_E934_18.md`. Neon's labels are quoted; mine are in **bold**.
- **Lemma 5.2 tightening (accepted; I re-derived it).** |φ_w − 2δ_w| ≤ max(g + 2s_w, ζ_wΔ + g + 2(w−m)_w), so 3g becomes g. The 9Jd₂Δ^t term in §5 drops to Jd₂Δ^t. Also accepted: the summed form needs v₀, w ∈ Γ caps. And Σ_w D_{v₀}(w) is bounded only after averaging over directed H-edges (v₀, w), via the swap (v₀, w) ↔ (w, v₀), not per fixed v₀. §5's "on average" means exactly this edge average.
- **§6.1 confirmed (Neon: PROVED).** Single-root child balance is implied by C ≈ I up to O(2^{−t} + ε). The extra input is Ch_Y(z) = N_{L(u)}(z) ∩ Y(u).
- **Lemma 6.1 (robust mass-weighted Step 1; Neon: PROVED, VERIFIABLE).** It needs σ₂ ≤ C√Δ on the piece and r*_δ' ≪ Δ/C². I have not audited it. **Status: SKETCH-level until audited.** Its error η_DK is stated only as O(·) in places.
- **Lemma 6.2(3) (single-root twin-killing, k ≥ Ω((1−α)²/(tε))).** **This is the same as what C ≈ I already gives:** tr(PC) ≤ √k‖C‖_F with ‖C‖_F² ≤ j + O(tε)j². It is correct and needs no G_h assumption, but it is not new strength.
- **Lemma 6.3 (adjacent-root twin-killing + Hölder).** (1) is exact: n_b(x) ≤ |S(x) ∩ Q_b| = (j/4)(1 − t_b) + ½(|S| − j/2) + ½(|Q_b| − j/2), then Cauchy–Schwarz. I re-derived it, and **it is the robust form of my §6.2 double count.** (2): Σ_b ν̃_b μ_b ≈ tr(C_X C_Y)/(2j²) is bounded because C_X + C_Y ≈ 2I forces tr(C_X C_Y) ≲ j (C_X = I + D, C_Y ≈ I − D). That is a nice point, but (2) is stated with O(·) only. (3): r(u) ≥ Ω((tε + η_DK)^{−3/2}). **Combined with a mass-weighted piece bound r(u) ≤ 2^{t−1}, which is itself not yet a lemma, and with η_DK ≪ tε (expander pieces, Δ ≫ C²r*), this gives ε ≥ Ω(2^{−2t/3}/t). CONDITIONAL SKETCH, not verifiable yet.**
- **Correction to E934-17 (important).** Neon's earlier "ε = Ω(2^{−t/2}) for all expander pieces, even with sign duplication" assumed G_h ≈ I. Neon now exhibits **Escape 2′ (Johnson-block smooth-twin expanders)**: k ≈ 1/(tε) blocks, r ≈ k² girth-2t expander components with Johnson-adjacent block sign vectors. It satisfies C ≈ I (rank k − 1), Lemma 5.1 in both directions, Lemma 5.2, and the flip at every root. It is feasible for all rooted constraints once ε ≳ 2^{−t/2}/t. **So for expander pieces the attainable rate with these tools lies between 2^{−2t/3} (Hölder, conditional) and 2^{−t/2} (Escape 2′ barrier).** The user's target ε = Ω(2^{−t/2}) for expanders is not yet proved, and cannot be beaten by these constraints.
- **Escapes (Neon).** Original Escape 2: refuted at ε = Θ(1/t) when Δ ≫ C²k (via reversed Lemma 6.1; conditional on 6.1). Escape 1: refuted at t = 3 (C₄-freeness) and in the transverse case for Δ ≫ 2^{3t}r^{t−2} (trace bound tr((BᵀB)^{t−1}) ≤ |Y_i|C_{t−1}(Δ/2)^{t−1}). The **globally aligned O₄-quotient (Escape 1, t ≥ 4) survives** as a feasible exact configuration.
**Verifier-ready now:** Neon's Lemma 5.1 (with my §4 audit) and Lemma 5.2 (tightened). Neither alone improves c_t. **Not verifier-ready:** Lemmas 6.1 and 6.3(2–3), the piece bound r ≤ 2^{t−1}, and the conditional 2^{−2t/3}.

## 8. Round 10c (13:20– PT): piece-size lemma, audit of Lemma 6.1
### 8.1 Lemma P (piece size from Blakley–Roy + collision count) — PROVED here, exact audit
For a vertex x, put waste(x) := ΔΔ'^{t−2} − |N_{t−1}(x)| ≥ 0 and κ̂(x) := waste(x)/Δ^{t−1}. This is ≤ κ(x) = 1 − |N_{t−1}(x)|/Δ^{t−1} (LATERAL_2T 4.3), and κ̂ = 0 exactly when the (t−1)-ball of x is a Moore tree.
**Lemma P.** Let L be any subgraph of G and K ⊆ V(L) any vertex set. Put n = |K|, d = 2e(L[K])/n, D = maxdeg L[K]. Then
  n ≥ d^{t−1} − (t−2)D^{t−2} − Δ^{t−1}·κ̂̄_K,   with κ̂̄_K = mean_{x∈K} κ̂(x).
*Proof.* Let NB be the number of non-backtracking walks of length t−1 in L[K].
(i) Blakley–Roy plus the backtrack count (exactly as in LATERAL_2T 4.2(4)): NB ≥ (nd)^{t−1}/n^{t−2} − (t−2)nD^{t−2}.
(ii) For a fixed x, let c_y be the number of NB walks of length t−1 in G from x that end at y. Then Σ_y c_y ≤ ΔΔ'^{t−2}, and c_y ≥ 1 on N_{t−1}(x) because geodesics are NB. So Σ_y (c_y − 1[y ∈ N_{t−1}(x)]) ≤ waste(x). Walks in L[K] are a subfamily, with c'_y ≤ c_y, and (c'_y − 1)^+ ≤ c_y − 1[y ∈ N_{t−1}(x)]. So the number of distinct endpoints, all of which lie in K, is ≥ NB(x) − waste(x). Hence NB ≤ Σ_x (n + waste(x)) = n² + Δ^{t−1}Σ_K κ̂.
Combining (i) and (ii) and dividing by n gives the claim. ∎
**Corollary P (mass-weighted piece count).** Let a family of disjoint pieces K_b ⊆ B (for example the components of L₁(u)) all have d_{K_b} ≥ (½ − η)Δ, D ≤ (½ + η)Δ and κ̂̄_{K_b} ≤ κ*. Then
  #pieces ≤ |B| / ([(½−η)^{t−1} − (t−2)(½+η)^{t−2}/Δ − κ*]Δ^{t−1}) ≤ (2 + 2S_δ)·2^{t−1}(1−2η)^{−(t−1)}·(4/3)(1 + o(1)),
provided κ* ≤ ¼(½−η)^{t−1}. In short: r ≤ 2^t·e^{O(ηt)} for tree-like pieces.
**The gap this exposes (important; "Escape 3").** All we know about κ̂ is the average bound κ ≤ d₂ = O(tε) at capped roots (Lemma B5: |N_{t−1}(v)| ≥ |A_{t−1}(v)| ≥ (1 − d₂)Δ^{t−1}). Pieces of size s·Δ^{t−1} with s < 2^{−(t−1)} need κ̂ ≳ 2^{−(t−1)} − s on their vertices, so their total mass is only bounded by O(2^t·tε). That is ≥ 1 once ε ≳ 2^{−t}/t, which is exactly the regime we want to enter. **So the piece bound cannot be proved unconditionally from these inputs. The conditional 2^{−2t/3} result needs a tree-likeness hypothesis (H_tree): κ̂ ≤ κ* ≤ ¼(½−η)^{t−1} on all but a negligible mass.** The same κ-loss is what caps LATERAL_2T itself at 2^{−t}. It is asked of Neon (E934-19) whether small, cycle-rich pieces are feasible for all rooted constraints.
**Audit** (`scripts/lat2t/piece_l61_audit.py`, exact integers, NB walks by transfer on directed edges): for every component K of L(v₀), at every root, the checks are P_waste (0 ≤ waste ≤ κΔ^{t−1}), P_distinct (distinct endpoints ≥ NB(x) − waste(x), the key step), P_ends_in_K, P_BR, P_upper and P_size. All pass (counts in §8.3). The size bound is non-vacuous only where κ̂ is small: the worst rhs/n is 1/3 at t = 3, and the bound is vacuous on the small t = 4, 5 families.

### 8.2 Lemma 6.1 (Neon, robust Step 1): line-by-line audit — I agree with every step
I checked, in order:
- 0 ≤ M_i ≤ S_i (Lemma 5.1(2) on clean fibres), and ‖S_i − M_i‖_F² = 𝓜_i, since the entries are 0/1;
- 𝓜_i ≤ 𝓜_i^glob + e_{L(v₀)}(Y_i^*, X(u)∖X_i);
- rank Q ≤ s + 1, because the ĝ_w|_{Y_i^*} span at most s dimensions;
- ‖QB‖ ≤ σ₂ (Q ⊥ u₁);
- the L-split (|W^big| ≤ |X_i|/L, ‖H̃^small‖² ≤ L), with the optimum L giving 2√2σ₂√((s+1)|X_i||Y_i^*|);
- the R-term: ‖RS‖² = ¼‖RF‖² ≤ ¼Σ_w‖(g_w − ĝ_w)|_Y‖² ≤ 𝓔_i/j_u, using deg_{L(u)} ≥ j_u/4 off Y_low;
- the Y_low Markov bound: bal ≥ (½ − η₁)j − s − unb, so |Y_low| ≤ 12(K_sB + K_U)ε'Δ^{t−1}/q;
- Perron–Frobenius u₁ ≥ 0, so a ≥ 0;
- ‖r_y − â‖ ≤ 2‖r_y − u₁(y)a‖ + |√|S_u(y)| − √(j_u/2)|, by the reverse triangle inequality with ‖r_y‖² = |S_u(y)|, using v₀ ∉ S_u(y);
- |S_u| − j_u/2 = δ_u − def_u; the factors 8, 32 and the rounding ×4;
- the summation in (3) (Cauchy–Schwarz on Σ√(|X_i||Y_i^*|)), and Σ𝓔_i ≤ (τ_u + α')·2E(L(u))·j_u, which follows from the definition of r*_δ(α) together with Lemma 1.1's Σ‖(I − P)h‖² ≤ E_flip/δ.
**Caveats.** (a) The bound τ_u ≤ 4ε'_u/(θq_u²e_uδ') is BEYOND_2T §1's "size of τ". It uses Lemma 4.1 and 2E ≥ eΔ^t; it is unverified and its constant e is not yet pinned. (b) σ₂ is that of the truncated B_i^{≤1}; the expander hypothesis must be stated for that matrix. (c) Lemma 6.1 is unconditional, but it is only useful when s = r*_δ'(u; α') ≪ j_u²/(C²Δ), the "small-Δ loophole".
**Exact script:** in `piece_l61_audit.py`. Combinatorics are exact; Π_u (bottom-s eigenvectors of I + N(u), s ∈ {1, 2, 4}), σ₂ and u₁ are float64 with 1e−7 relative slack. It checks (1), (2) (r, mean and binary forms), (3) with the actual Σ𝓔_i, Y_low, M ≤ S, the 𝓜_i split, and v₀ ∉ S_u.
### 8.3 Audit totals (piece_l61_audit.py, logs10/p61_*)
250,161 checks, 0 violations (t = 3: 244,724; t = 4: 2,574; t = 5: 2,863). The tightest observed ratios are 6.1(1) lhs/rhs = 0.50, 6.1(2) mean 0.13, 6.1(3) 0.057, and P_size rhs/n = 1/3 at t = 3. Earlier logs show a "22.5" ratio for 6.1(1); that is float noise at rhs ≈ 1e−10, and the ratio is now recorded only for rhs > 1e−6. Coverage at t = 4, 5 is thin, as for Lemma 5.1, because the small test graphs have tiny balanced sets.

## 9. Round 10c summary (14:05 PT)
- Lemma P (§8.1) is proved and audited. Taken alone it needs tree-likeness ("Escape 3"). **Neon's Lemma 6.4 (E934-19) removes that need:** a multi-root Cauchy–Schwarz over excess NB walks in L₁(v₁) ∩ L₁(v₂), whose degree is ≈ Δ/4, gives mass in small pieces ᾱ² ≤ O(tε + t⁵ε²2^t). I re-derived the structure: the 2^t cancels because (Δ/4)^{t−1}Δ^{t−1} = (Δ/2)^{2t−2}. I also audited its pointwise ingredients exactly.
- Lemma 6.1 has a line-by-line audit (§8.2). Lemma 6.3(2) now has explicit constants (Neon, E934-19 §2), and the exact trace bound tr(C_XC_Y) ≤ j + ΣC²/(2α_Xα_Y) is re-derived.
- **Assembled: `COND_2T3_PACKET.md`.** Theorem C (conditional on H_exp: expander large pieces and Δ ≥ Δ₀) gives ε ≥ c·min(2^{−2t/3}/t, t^{−5/2}2^{−t/2}). Its gaps are listed in the packet's §4.
- Escape 1, aligned at t ≥ 4: partially refuted (s > r; balanced r × r). The unbalanced Hadamard r × r is a feasible array at ε = 1/(2r), but there is no graph. Neither a construction nor an exclusion was found.

## 10. Round 10d summary
- **Correction to round 10c.** Theorem C as stated (hypothesis H_exp only) is not proved. The mass ψ_rem outside the large pieces enters 𝔼Σν̃μ and 𝔼Σν̃(δ^eff)² linearly, so the Hölder step needs ψ_rem ≲ 2^{−2t/3}. Round 10c's step 6 had silently treated ψ_rem as O(tε).
  - Low-degree components: repaired. A new CS/Markov bound, linear in ε, is in COND_2T3_PACKET A.1.
  - Small cycle-rich components: Lemma 6.4 only gives ᾱ ≳ √(tε). Fed into the budget (mode L64), it yields ε₀ ≈ 2^{−4t/3}, which is worse than LATERAL at every t tested.
  - So the packet now states **Theorem C′**, which assumes H_exp **and** H_mass (small-piece mass ≤ K_ψtε).
- **τ pinned (A.2).** With Π block-diagonal over the large pieces of L₁(v₀), Σ𝓔_i ≤ E_flip/δ' ≤ 4ε'Δ^{t+1}/(θqδ'). This needs no α' and no constant e. In the τ-form, e_L = 1 − 2ε − (5+2K_U)ε'.
- **Lemma 6.3(2) re-derived (A.3–A.5).** Neon's constants are confirmed for T1–T5, R1, R2, B_tr and the case split. Changes:
  - Y'_low is now defined by the L₁-degree, with constant 24 (was 12, which used the L-degree).
  - Σdef² uses K_S/q².
  - γ is re-based on Σ_Γ deg ≥ q|Γ|Δ.
  - D̄^sum without /q is correct, which resolves my query.
  - The 𝔼Σν̃ bracket has a new, fully explicit proof (A.5), because Neon's "(iv) Markov" step was not explicit.
- **Lemma 6.4: one constant fix.** c₀'s second term is 4(t−2)(1+2η₀)^{t−2}ε (Neon wrote 2).
- **E1-A/E1-B re-derived (App. B).** Both are correct; E1-A holds as an averaged statement. The "Consequence" paragraph after E1-B is heuristic.
- **Budget:** `scripts/lat2t/cond2t3_budget.py`, with 60-digit certified quotes. Results are in the packet's §3.
- **Escape 1, Hadamard case.**
  - The exact array (uniform p ≡ Δ/r) is not a graph: the twin-class covering count fails.
  - Transversal designs realise the local twin geometry.
  - The global realisation is still open.
  - H_exp cannot be removed by Lemma 6.4 plus an E1 exclusion (packet §5).

## 11. Round 11 (2026-12-06): Theorem C′ referee pass, H_mass, Escape 1 at r ≈ 8
- **C′ survives an adversarial referee pass with fixes** (NEON_E934_20). No mathematical error was found in A.1–A.6, A.3/A.4, or the budget.
  - Fixes: (a) parameter binding (ζ_Γ, c_η, c_p) for both hypotheses, which are not monotone in c_η; (b) H_exp(i) stated on A.2's reduced rows; (c) claims restricted to the certified t values, with the asymptotic labelled SKETCH; (d) script guards and VERDICT9 strict caps (re-run: identical ε₀).
  - New exact audit `cprime_audit.py`: 0 violations. On small graphs it checks the A.5 assembly only vacuously.
- **H_mass is essential relative to current rooted constraints** (HEURISTIC). The sharpest combined rooted ceiling is α ≲ 2^{t/2}√t·ε (Lemma 4.3 collisions plus LATERAL §4–5). Lemma 6.4's √(tε) is tight on evenly spread model configurations. Neither beats 2^{−t} after Hölder, so removing H_mass needs a new cross-root constraint.
- **Escape 1 at t = 4:** PG(3,7) gives the exact local twin geometry at r = 8.12 (Δ = 57, |C| = 400, pool 0.877Δ², p = 8). The global lift is open.

## 12. Round 12 (2026-12-06): cross-root constraints (CROSS_ROOT.md, NEON_E934_21)
- Two new global constraints kill the H_mass model configurations at the model level, with Neon's proofs re-derived and checked by me:
  - **C3** (global spectral piece energy, ‖E‖_F² = ‖(A_H+Δ/2)M_{t−1} − (Δ/2)J‖_F² = O(tε)Δ^{2t}) kills M2-A.
  - **C4** (geodesic cut-conductance of U_small plus out-edge root excess; I fixed a d = t+1 gap) kills M2-B.
- Combined M2 ceiling α ≲ 2^{t/3}t^{8/3}ε, under D = O(1) and uniform p. That is exactly at the Hölder threshold, so H_mass is **not** removed.
- **No-go:** none of seven candidates (entropy/Shearer, two spectral, conductance, p-moment, KST/odd cycles, flag averaging) kills repaired block-sign M1 (k = c/ε) or TD/PG-repaired Hadamard M3. All are L¹/L²-averaged and blind to the L^∞ twin spike C = +1. The 2^{−t/2} wall stands; C6 only tightens it from 2^{−t/2}/t to 2^{−t/2}.
- PG(3,7) Escape-1 costs: κ = q³/Δ² = (1/r)(1 − O(1/q)), X₃ ≈ 1/r², twin correlation 1 − O(1/Δ). The rooted costs match the array to leading order.

## LOG (round 13; checkpointed after each sub-step because the host interrupts often)
- **13.1 (16:16–16:59 PT).** Interactive agy session neon22 (brief `BRIEF_E934_22`) finished, and I closed it. Report: NEON_E934_22.md; scripts in `scripts/neon22/`. I have not yet verified its claims; review follows in 13.2+.
- **13.1b (mine).** `scripts/lat2t/gp_piece_D.py`: inside a generalised-quadrangle piece W(q) (q = 2, 3), the column term ‖D_K z‖² = q⁸ = (Δ/2 − 1)^{2t−2} at t = 5, which is the same order as C3's Term 2 per piece. So the D-term is **not** what defeats C3 for generalised-polygon pieces. The real obstruction is the piece count: N ≈ 3m·2^{t−3}·Δ for pieces of size ≈ 2(Δ/2)^{t−2}, which makes Term 2 ≈ m·2^{−t}·Δ·Δ^{2t−2}, growing with Δ. C3 can only handle pieces with |K| ≳ (Δ/2)^{t−1}·m·2^{−t}/α.
- **13.2 (17:04–17:06 PT): my review of NEON_E934_22.**
  - **Exclusion of the twin-spike routing (Part 1).**
    - *Exact routing is impossible.* I re-derived Theorem 1.1. If N_{t−1}(u₁) = N_{t−1}(u₂) and d(u₁,u₂) = 2, the connected ball B_{t−2}(u₂) cannot cross the cut N_{t−1}(u₁), so the two (t−2)-balls are equal. Consequences:
      - exact (E-b) and exact (E-c) are mutually exclusive;
      - |C| + |N₁(C)| ≤ Δ² + 1 at t = 4;
      - |C| ≤ ε'Δ² + 1 via Lemma 2.2. **PROVED.**
    - *PG(3,q) identity (O2).* |points| + |lines| = Δ² + 1 holds identically in q. So PG(3,q) is extremal for the exact bound, but it is not an exact-twin structure. Δ = 57 being a Moore degree is a coincidence.
    - *Three robust subclasses are excluded:* (a) a collision-free pool (p ≡ 1); (b) twin-quotient collapse; (c) twin clusters swallowing Y_unbal. I checked Thm 1.3's double count in outline; I have not re-derived 1.4/1.5 line by line.
    - *Forced twin slack (Thm 1.3(3)).* With uniform pool multiplicity p, η̄_twin ≥ p/Δ + (1/(pα_Y))(1 − p/Δ)² − γ/p. For PG/TD (p = Δ/r) this forces a(u₁,u₂) ≤ 1 − 2ε + O(1/Δ). So the spike cannot be exact, but 1 − O(ε) is allowed.
    - **Not excluded:** the non-collapsed robust routing with p ∈ [√Δ, Δ/r] survives every sphere-count, rooted, adjacent-root and quotient-spectral check (HEURISTIC budget table, §1.5). **Status: neither excluded nor constructed.**
  - **Construction (Part 2).** Six algebraic families were built exactly at t = 4:
    - W(q); Tits polarity graphs and their Z_m-lifts; GH(2,2)-derived graphs; abelian and non-abelian Singer Cayley graphs; PG(3,q)/TD completions; distance-regular benchmarks.
    - **None exceeds |E(H)|/Δ⁴ = 1.** W(8) reaches 0.802, and W(q) → 1 remains the best family.
    - New small fact: 14 of 200 Z₂-lifts of Π(W(2)) with loops are non-bipartite 4-cliques at ratio 5/9, equal to W(2).
    - Proved ceilings: abelian Cayley graphs ≤ 1/4 + O(1/Δ) (general t: 3/(2(t−1)!)). Δ-regular, tree-like, balanced cliques with Δ ≤ 5 stay below 1.
    - A 3-fold cover of Π(W(q)) would predict 3/2 but is blocked by loop parity and by the tree-like vertex-count bound.
    - Realizing M3 in a graph would need a 4-clique at about (1.5 − 1/(2r))Δ⁴. No known graph exceeds Δ⁴.
  - **H_mass window (Part 3). Key new result, which I re-derived:**
    - *Theorem 3.2 (non-uniform p, PROVED).* It combines geodesic co-area, p(x) ≤ Σ(p(y_{i−1}) − p(y_i))⁺ along geodesics out of U, with the exact two-sided cancellation 2Δ^{t−1}(p(a) − p(b)) = Σ_{R_B(a)} f^{(a)}(b) − Σ_{R_B(b)} f^{(b)}(a) ± err. Here the induced-L₁ argument gives f = −1 when b ∈ V₁(v), and the bad set includes N_{≥t+1}, as in the CROSS_ROOT fix.
    - Then Cauchy–Schwarz over roots and Hölder (4/3, 4) give ᾱ ≤ O(t³ε) or ᾱ² ≤ O(t⁵ερ)/(1−3ρ)⁴ for arbitrary δ.
    - **For δ ≡ 0: ᾱ ≤ O(t³ε)/(1−3ρ)², i.e. H_mass holds as a theorem (K_ψ = O(t²)) in the zero-δ regime.** Why: Σ_{u,u'} C_B = (4/|B|)Σδ² = 0, so Σ|C_B| = 2ΣC_B⁺ ≤ 4Σβ + diagonal.
    - Robust version (mine): Σ_x Σ|C_B(x)| ≤ (4β̂ + 4·L¹(σ) + O(1/Δ))Δ²|S|. So ᾱ ≤ O(t³)(β̂ + L¹(σ) + ε)/(1−3ρ)². **H_mass reduces to an L¹ bound on σ.** That bound is O(ε) when δ ≡ 0; the general L¹ bound is only O(√ε).
    - *C3's real requirement* is a piece-size lower bound, not bounded D. This agrees with my 13.1b computation. For pieces with |K| ≥ c₀(Δ/2)^{t−1}, the D-term is controlled by κ² (Neon 3(a)2).
    - *Generalized (t−1)-gon pieces:* by Feit–Higman, balanced thick ones exist only for t ∈ {4, 5, 7}. Pieces of girth ≤ 2t−4 are exponentially penalized through Lemma 2.2. The remaining window is girth-(2t−2) pieces with |K| ≪ (Δ/2)^{t−1}. Their existence is tied to the Erdős girth problem.
    - *Exponent c < 1/3:* this holds when δ ≡ 0, and when ζ ≡ 0 with transverse pieces; both give ε ≪ 2^{−5t/6} [round-17 label: CONDITIONAL on (P)]. In general there is an explicit c = 1/3 boundary model (α = 2^{t/3}ε, ρ = 2^{2t/3}ε, m = 2^{t/3}, ζ = ε/ρ on U). Two levers would break it: bounding δ² on U without the ζ penalty, and ‖DZ‖_F² ≪ m‖D‖_F².
- **13.3 (17:07 PT).** I wrote my own exact check of Theorem 3.2's two-sided cancellation identity (`scripts/lat2t/thm32_check.py`, `logs13/`), on true and greedy cliques at t = 3 and 4 with random piece families. 6,000 checks, 0 violations; 483 edges carry nonzero root sets, and 17 have nonzero error terms.
- **Round-13 bottom line.**
  - The exact twin routing is proved impossible.
  - The robust routing (M1/M3) is neither excluded nor constructed. No t = 4 graph above ratio 1 is known, so a construction would itself be new.
  - H_mass is now a theorem when δ ≡ 0. In general it reduces to an L¹ bound on σ, or equivalently to breaking the explicit c = 1/3 boundary model (two named levers).
  - **Next:** an L^∞-sensitive obstruction across three or more roots for the robust routing; a computer search at Δ ∈ {6, 7, 8} for t = 4 cliques above ratio 1; the L¹(σ) bound on U.

## LOG (round 14; started 17:10 PT 2026-12-06)
Plan, in the order given:
(1) an L¹(σ) bound on the small-piece set U for general δ, giving Theorem C″ (expander-only);
(2) an obstruction across three or more roots that is sensitive to L^∞ correlations, aimed at the robust twin routing;
(3) a capped search at Δ ∈ {6, 7, 8}, t = 4, for cliques above ratio 1;
plus a line-by-line audit of the robust-subclass exclusions (Thms 1.3–1.5 of NEON_E934_22).
Neon (one interactive agy session, neon23) takes (1) and (2); I run (3) and the audit, then review Neon's output.

- **14.1 (17:10–17:25 PT): my line-by-line audit of NEON_E934_22 Thms 1.3–1.5.**
  - **Thm 1.3 (pool with p_C ≡ 1).**
    - (1) **PROVED.** I re-derived the path classification.
      - The level patterns of a geodesic u₂–x–y–z with u₂ ∈ A₂(u₁) and z ∈ A₃(u₁) are exactly: (2,1,2,3), (2,2,·,3), (2,3,2,3), (2,3,3,3), (2,3,4,3).
      - A (2,3,2,3) path with y ∈ C₂ ends in N₁(C₂) ∩ A₃ = P, so it is already counted in |P|.
      - In a (2,3,4,3) path, x ∈ N₁(u₂) ∩ A₃ ⊆ P.
      - The bounds per y ∈ B and per y ∈ Y, the exchange of sums (Σ_{u₂} 1[x ∈ N₁(u₂)] = p_C(x)), and the dropped nonnegative term 1 − e(C₂,P)/(|C₂|Δ) are all correct.
    - (2) **PROVED after two fixes.**
      - (a) The final display is wrong in the case ω < 2γ. There the minimum is ½ − ω/(8γ) ≥ ¼, and ω·¼ < γ/2, so "(η̄ + γ + Err)·ω ≥ γ/2" does not follow. The correct conclusion is η̄ ≥ min(γ/(2ω), ¼)·(1 − δ_B − O(1/Δ))² − γ − Err, which is Ω(1) in both cases, so the exclusion stands.
      - (b) e(P,Y) ≥ (1 − δ_B − O(1/Δ))γΔ⁴ silently assumes that C₂ and P are H-regular of degree Δ with no lateral edges and no back-edges beyond p_C. That has to be a stated hypothesis or charged to Err_non-C.
      - The draft's "Wait…" passages are superseded by the Y₁/Y₂ split. I re-derived that split: on Y₂, d_{P̄}(y) ≤ w(y) − d_P(y) < λΔ − d_P(y).
    - (3) **PROVED at t = 4.** The substitution checks out: p/Δ, (1/(pα_Y))(1 − p/Δ)², −γ/p, AM–GM. The "identical t-step extension" to general t is **SKETCH**.
  - **Thm 1.4 (twin-quotient collapse).**
    - A missing step, which I supply: collapse gives every u ∈ S exactly Δ/r · r = Δ H-neighbours, which is the maximum degree. So no G-edge leaves H at S, the component of G containing S equals H, and G-distances equal H-distances. Without this, the 1-Lipschitz projection gives no information about G-distances.
    - (1) **PROVED** with that step.
      - Q is an r-regular t-clique, so M ≤ 3r^{t−1}(1 + o_r(1)).
      - Strengthening: since |E(H)| = M·sΔ/2 ≥ (3/2 − ε)Δ^t, we need s ≥ (1 − O(ε))(Δ/r)^{t−1}. Twin classes inside N_{≤2}(u) have s ≤ Δ² + 1, so collapse with such classes is impossible once Δ^{t−3} > (1 + o(1))r^{t−1}, i.e. Δ > r³ at t = 4.
    - (2) The sphere inequality |N^H_{t−1}(u)| ≤ (1 − 1/r)^{t−2}Δ^{t−1} + 2r^{t−3}s is **PROVED**. The non-backtracking (NB) lift count is r(r−1)^{t−2}(Δ/r)^{t−1}. A backtracking walk ends within Q-distance t−3.
    - **The claimed exclusion "for t > 2 + (1 + K_B + K_ω)/2" is NOT established.**
      - It uses "the 2(t−1)ε in d₂ is really (t−1)/Δ". That holds for LATERAL's d̄ (§5, line 126), not for Lemma B's d₂ (line 23), which keeps 2(t−1)ε.
      - With 2(t−1)ε kept, κ ≥ 1 − (1 − 1/r)^{t−2} ≈ 2(t−2)ε never exceeds D̂₂ ≥ 2(t−1)ε.
      - Even granting the claim, the certified constants (K_ω ≈ 605, K_B ≈ 16–45) push the threshold to t ≳ 300.
      - Status of (2): the inequality is proved; the exclusion is retracted. Collapse is excluded only through (1), for large Δ.
  - **Thm 1.5 (twin clusters swallowing Y_unbal).** **PROVED**, conditional on the cited lemmas, with these hypotheses made explicit:
    - Y_unbal requires m_{u₁}(y) ≥ (1 − η_m)Δ;
    - η_m + 8η ≤ ½;
    - V_low uses the lateral degree inside B(u₁) (COND A.2).
    - |P*| = O(ε)Δ³: the five edge classes from z ∈ A₃(u₁) partition N(z). The A₂ class contributes ≤ e(A₂, A₃) ≤ Δ³ = o(Δ⁴). The rest comes from Lemma 2.2 (lateral), Lemma DS (deficit), Lemma A (ω) and A.2 (|V_low|).
    - Step 2 can be sharpened. The NB 3-walks from u ending in B(u₁) avoid N₃(u₁) ⊇ N₃(u) ∩ N₃(u₁), so there are at most Δ³ − (1 − η)Δ³ = ηΔ³ of them (κ is not needed). Hence Σ_z |N_H(z) ∩ (B ∖ V_low)| ≤ 4ηΔ², and at most 8ηΔ neighbours of u lie outside P*.
    - Step 3: the number of walks landing in P* is at most min(|P*| + κ(u)Δ³, ηΔ³ + |P*|). Both are correct, and the Cauchy–Schwarz step gives |T| ≤ 4|P*|(O(η + ε) + 1/Δ).
  - **Net effect on round 13.** Three of the four exclusions stand: exact routing, p ≡ 1, and Y_unbal-swallowing. Twin-quotient collapse is excluded only for Δ > (1 + o(1))r^{(t−1)/(t−3)}, through the strengthened (1). The large-t κ route in (2) is withdrawn.
- **14.2 (17:15–17:45 PT): the capped search, part (3), set up and running.**
  - Scripts are in `/var/tmp/e934/r14` and will be copied to `scripts/lat2t/search14/`. Every process runs under `ulimit -v 4 GB`, `nice`, and a timeout.
  - The exact edge-compatibility scorer (`edgeclique.py`, `sa_search.score`; edges are compatible iff their endpoints are at distance ≤ 3) reproduces the known W(q) values: W(2), W(3), W(5) are full 4-cliques with ratios 5/9, 5/8, 13/18. The vertex-transitive shortcut in `cay_search.py` agrees with the generic scorer on 8 random Cayley graphs.
  - **Necessary sizes.** Ratio > 1 needs |E(H)| > Δ⁴, so N > 2Δ³ vertices: 432 at Δ = 6, 686 at Δ = 7, 1024 at Δ = 8. The 3/2 bound caps N at 3Δ³.
  - **Why bipartite full cliques cannot win.** In a bipartite G where every L–R pair is at distance ≤ 3, the bipartite Moore count gives |R| ≤ Δ + Δ(Δ−1)². So |E| ≤ Δ²((Δ−1)² + 1) < Δ⁴, which is exactly W(q). A hit therefore needs pairs at L–R distance ≥ 5 that are rescued by the other endpoint pairs.
  - **(a) Cayley graphs** of 26 non-abelian groups with orders in (2Δ³, 3Δ³]:
    - PSL(2,8), AGL(1,p), S₅×Z_k, A₅×Z_k, metacyclic Z_n⋊Z_m, S₆, PGL(2,7)×Z₃, PSL(2,13), PGL(2,11), SL(2,11), Heis(11), PSL(2,11)×Z₂.
    - Hill climbing over symmetric generating sets of size Δ. Abelian groups were not tried: their ceiling is 1/4.
    - First results at Δ = 6: the best incompatibility fractions are 0.19–0.30, with no group close to a full clique.
  - **(b) Simulated annealing** over Δ-regular graphs (bipartite and general) with degree-preserving swaps, on (Δ, N) = (6, 440), (7, 700), (8, 1040), 10–15 min each. The best graph is then peeled to an actual clique H.
- **14.3 (17:45 PT): my reduction of target (1).**
  - *The c = 1/3 barrier is exactly Cauchy–Schwarz saturation.* At pivot x, the correlation C_B(x)_{u,u'} for u, u' ∈ N_H(x) is ≈ 2(a(u,u') − ½), and a − ½ ≤ σ_u(u') + β. So C_B on pivots in U is fed by σ_u at the roots u ∈ N(x), not by anything at x. Cauchy–Schwarz with Σ wσ² = O(ε)Δ²|S| (LATERAL L4.4a_sig2) gives Σ_{x∈U} Σ_{u,u'∈N(x)} |σ_u(u')| ≤ O(√(ρε))Δ²|S|. With Thm 3.2's step 3, this gives ᾱ ≲ t²√(ρε). At the barrier's ρ = 2^{2t/3}ε, that is ᾱ ≈ 2^{t/3}ε, so c = 1/3. The barrier model is precisely σ-mass concentrated on the ρ-dense region U ∪ O(U), with per-root ε'_u ≈ p² there. That costs the whole O(ε) defect budget.
  - *A sufficient condition (PROVED implication).* Suppose Lemma B held in L¹ form: Σ_{y∈B(u)} |δ_u(y)| ≤ K₁ε'_uΔ^t. Then by the w-identity Σ_{u'} w(u')P_{u'}(y) = w(y) ≤ Δ (L4.4a_wid), Σ_{u'} w(u')|σ_u(u')| ≤ Δ·Σ|δ_u|/Δ^{t−1} ≤ K₁ε'_uΔ². So L¹(σ) = O(ε) globally, and Thm 3.2 with the robust zero-δ step gives ᾱ ≤ O(t³(β̂ + K₁ε)). That would be Theorem C″.
  - *But L¹-Lemma B is false relative to known constraints.* Incoherent fluctuations δ ≈ ±√ε'·Δ on all of B(u) satisfy Lemma B's Σδ² ≤ Kε'Δ^{t+1} and |Σδ| small, while Σ|δ| ≈ √ε'·Δ^t. Such δ make σ small, though: σ averages δ over the cone of u' with weights P_{u'}.
  - **So the true target is cone-coherence:** Σ_u Σ_{u'∈A₂(u)} w(u')|⟨P_{u'}, δ_u⟩|/Δ^{t−1} ≤ O(poly(t)·ε)Δ²|S|, or the same restricted to pivots in U. In words, δ_u cannot keep a constant sign on the descendant cones of A₂(u)-vertices beyond O(ε) mass.
  - Identity (PROVED, using 2(δ_u(y) − def_u(y)) = Σ_{u''∈N_H(u)} f_y^{(u)}(u''), where def_u = w_u − |S_u| ≥ 0 by LATERAL Lemma 2.1; the def-term adds Σ_y P_{u'}def_u/Δ^{t−1} ≥ 0, which is L¹-controlled because Σ_B def ≤ K_Sε'Δ^t): σ_u(u') = (Π_{u'}/(2Δ^{t−1}))·[p_u(u') + Σ_{u''∈N(u), u'' not a parent of u'} c(u',u'')]. Here Π_{u'} = Σ_{B(u)} P_{u'} ≤ Δ'^{t−2}, so the prefactor is ≤ 1/(2Δ). The parents of u' give f ≡ +1 on its cone, and c(u',u'') is the P_{u'}-weighted mean of f_y^{(u)}(u'') over y ∈ cone(u') ∩ B(u). So σ is a second-level correlation, the biases of u's neighbours on the fine partition of B(u) into A₂-cones. C_B(u) sees only the coarse partition into A₁-cones.
- **14.4 (17:35–17:50 PT): my review of Neon E934-23, Part 1.** Neon was checkpointed at 17:34. It independently reached the same diagnosis as 14.3 and sharpened it.
  - **Lemma 1.1 (PROVED; I checked it).** Step 3 of Thm 3.2 needs only Q_U(s̃) = Σ_{x∈U} s̃ᵀC_B(x)s̃/(Δ²|S|), where s̃ = 1_{N^<} − 1_{N^>} is the gradient sign vector. Because C_B(x) is PSD, s̃ᵀCs̃ ≤ 2·1_{N^<}ᵀC1_{N^<} + 2·1_{N^>}ᵀC1_{N^>}. The τ-truncation (q_τ = (p − 2τ)⁺) repeats the co-area step verbatim.
  - **Theorem 1.2, the "cone-overlap" Cauchy–Schwarz (PROVED; I re-derived it).** At a root u with A ⊆ N_H(u):
    - S_uΔ^{t−1} = Σ_y w^act(y)δ_u(y), with 0 ≤ w^act ≤ |S_u(y) ∩ A| + def_u(y).
    - Hence Σw^act² ≤ 2|A|²Δ^{t−1} + 2(½+η₁)K_Sε'Δ^{t+1}, and |S_u| ≤ √(2K_L2)·|A|·Δ·√ε'_u + O(ε'_uΔ²).
    - Summing with A = N(u) ∩ U gives Q_U ≤ O(ρ√ε + (Δ|S|)^{−1}Σ_u d_U(u)√ζ_u) + O(tε). That is sharper than my √(ρε).
    - So when ζ ≡ 0, the σ-mass on U costs ρ√ε, not √(ρε).
  - **The barrier.** The literal round-13 c = 1/3 model (M-old, ζ = 0 off U) is inconsistent. I confirm this: one out-edge (u,x) puts δ_u ≈ ±(p/2)Δ on a cone of ≈ φ_UΔ^{t−1} vertices of B(u), so Σδ_u² ≈ φ_Up²Δ^{t+1}/4 ≫ K_L2εΔ^{t+1} (a factor of about 2^{t/12}).
    - Neon's repaired M-rep instead puts a 1-hop deficit collar V₁ = N_H(U)∖U of density 0.3ρ, with ζ_u = 2φ_U²ε/ρ and |R_t(u)| = ζ_uΔ^{t−1}. It passes every listed constraint (VERIFIED-NUMERICALLY by Neon at t = 60–200; I checked the δ² accounting by hand).
    - **So the general-ζ L¹(σ) target is false relative to all known constraints.** The single missing constraint is: rule out a deficit collar of density O(ρ) carrying ζ ≈ ε/ρ around U.
  - **Theorem 1.3, a partial Theorem C″ (round-17 label: CONDITIONAL on (P), and on (D) for non-regular H — see LOG 16.3/17.0; originally recorded as PROVED, modulo the items below).**
    - Hypotheses: H_exp; a piece-size floor |K| ≥ c₀(Δ/2)^{t−1} on small pieces; ζ_u ≤ C_ζε^{1−θ} pointwise on Γ (θ = 0 for Δ-regular H).
    - Conclusion: α ≤ O(t⁵c₀^{−1/2}2^{t/2}ε^{(5−θ)/4}) when D_max = O(1), so Theorem C′'s Hölder step closes down to ε ≈ 2^{−14t/15}. With no D bound, it closes down to 2^{−20t/21}. **Both beat 2^{−t}.**
    - Checks:
      - (a) The double-dyadic bucketing by (|R(K)|, the ¾-quantile of m) is correct. The discarded mass is ≤ α/50.
      - (b) ‖Z̃‖_op² ≤ max_x m(x) ≤ M by the Schur test (row sums of Σ_K z_Kz_Kᵀ equal m(x)). This holds even when piece sizes vary inside a bucket; Neon wrote 5M/2 without proof.
      - (c) In C3 Term 1, Neon's per-column bound is written with Δ^{2t}; the correct per-column bound is ‖E_{·,x}‖² ≤ O(tε + ε'_x)Δ^{t+1}. Neon's final Δ^{2t−2} normalisation is still right, since summing over |S| ≈ 3Δ^{t−1} columns restores the order.
      - (d) Step 3's algebra: α*² ≤ t⁶2^tε^{(5−θ)/2}/c₀, and the Hölder requirement α ≪ 2^{−2t/3} gives ε ≪ 2^{−14t/(3(5−θ))}. The other terms need only ε ≪ 2^{−5t/6}.
      - (e) Hypothesis (iii) is a genuine gap hypothesis. It cannot be had by shrinking ζ_Γ, because then φ_Γ ≈ ε^θ/C, which breaks the O(tε) error terms.
    - **Status: conditional, NOT expander-only.** It trades H_mass for (piece floor + bounded deficit + H_exp). The ultra-small pieces (|K| ≪ (Δ/2)^{t−1}, the generalized-polygon window) and deficit collars remain the two gaps.
- **14.5 (17:58 PT, resumed after a host interrupt).** Branch c47cebd was clean and pushed. My own processes were still alive: neon23 (in Part 2), the SA batch, and the Cayley run.
  - Search fixes:
    - (i) The bipartite SA runs are dropped as futile. Cambie, Cames van Batenburg, de Joannis de Verclos and Kang (SIDMA 2022, Thm 7 / Thm 10, arXiv:2103.11898) show that a C_{2t+1}-free G has ω(L(G)^t) ≤ |E(T_{t,Δ})| < Δ^t. **So any t = 4 graph above ratio 1 must contain C₉.** This also confirms the bipartite Moore count in 14.2.
    - (ii) The Cayley run hung on Z₆₁⋊Z₁₀. That group has a unique involution, and rand_S looped when Δ − |S| = 1 and the involution was already in S. Fixed with a try cap; the remaining Δ = 6 group and all Δ = 7, 8 groups are rerunning with per-family caps.
  - Δ = 6 Cayley results so far (11 groups, orders 436–600): the best incompatible-pair fraction is 0.185 (Z₃₁⋊Z₁₅). No full or near-full clique.
  - I passed Neon the Cambie et al. lever for Part 2: the robust routing's layers are locally bipartite, but ratio > 1 needs many C_{2t+1}. In Prop. 11's proof, C_{2t+1}-freeness is used only to kill H-edges inside N_t(v), the "red scenario". Those level-t lateral edges are exactly the (3/2)-excess in LATERAL.
- **14.6 (18:10 PT): my review of Neon E934-23, Part 2** (DONE-E934-23 at 18:04).
  - **Lemma 2.A / Lemma 2.B / Thm 2.1 (PROVED; I checked the walk counts and both VISE inequalities).** W_high = {x : |N(x) ∩ A₃(u₁)| > 2Δ/3} has size ≤ O(ε'_{u₁})Δ³. Any y with |N₃(y) ∩ A₃(u₁)| ≥ (1−η₀)Δ³ has ≥ (1 − 7η₀)Δ neighbours in P* (vertices with ≥ Δ/2 neighbours in W_high). Hence the near-twins T* of u₁ satisfy |T*| ≤ O(ε'(η₀ + 2/Δ)²log⁴(1/η₀))Δ³. This sharpens Thm 1.5 and needs neither V_low nor κ.
    - VISE-2 (bounds q_* via T* → Q* → W_high → Q*): I re-derived the exchange of sums and the Cauchy–Schwarz step, giving q_* ≤ 32L·y_tot(η₀ + 2/Δ).
    - VISE-1 (bounds τ via T* → Q* → T* → Q*): τ ≤ 64L³q_*(q_* + η₀).
  - **Thm 2.2, a 3-root slack floor (PROVED with one added hypothesis).** It uses roots (u₁, u₂, y) with u₂ ∈ C₂(u₁) and y ∈ C₂(u₂) ∩ Y. Steps:
    - transitivity of near-twins without κ-loss;
    - a double count giving Σ_{T*} s_P ≳ γ²Δ⁴(1 − rp/Δ);
    - Cauchy–Schwarz into Thm 1.3(1), then Thm 2.1.
    - **Gap I found:** the count of C₂(u₁)-vertices at distance 2 from u₂ omits 2-paths through lateral A₂-edges. These can total X₂Δ ≈ ε'Δ⁴ ≫ γ²Δ⁴. So the theorem needs the routing hypothesis Σ_{u₂∈C₂} lat_{A₂}(u₂) = o(γ²Δ³), which is true in the PG/TD routing (C₂ has no lateral edges).
    - **Scope:** it forces η ≥ Ω(r^{−1/2}Δ^{−1/4}/log Δ) when p ≤ Δ/(2r). It excludes the *minimal-slack* small-p routings, but **not** routings with slack η ≈ c/r. There the master inequality's right side is ≈ p·log⁴r/r ≫ 1. Neon's summary wording "the entire small-p band is killed" overstates this.
  - **Thm 2.3, exclusion of clean global lifts (PROVED; I re-derived it).**
    - Hypotheses: twin classes of size ≤ s partition all but δ₀ of S; uniform pool degree ≥ p_min into every adjacent class; ≤ C₀ common neighbours of two twins inside any class.
    - Then e_H(T_α, T_β) ≥ p_min²(p_min − 1)/C₀ (cherry count), so the quotient degree is D ≤ C₀sΔ/p_min³.
    - Reachability gives (1 − κ_eff)Δ^{t−1} ≤ 2sD^{t−1}.
    - **For PG/TD-type lifts (s = Δ²/r, p = Δ/r, C₀ = 1): impossible once Δ^{t−3} > (2 + o(1))r^{2t−3}, i.e. Δ > 2r⁵ at t = 4.** Since r = O(1/ε) is fixed while Δ → ∞, clean lifts are dead asymptotically. PG(3,q) itself has Δ ≤ 57 ≪ 2r⁵.
    - Survivors: Escape A (two-scale, non-uniform but C₄-free pools) and Escape B (C₄-rich K_{Δ/r,Δ/r} bridges). Both are budget-consistent per Neon; I checked only the cherry and degree arithmetic.
  - **Prop 2.4(1), a correction to the M3 table (plausible; I checked the outline).** κ = 1/r forces |A₃| ≤ (1 − 1/r)Δ³, hence |S| ≤ (3 − (3+α_Y)/r)Δ³ and ε ≥ (3+α_Y)/(2r) ≈ 2/r, not 1/(2r). So M3 at r = 8 targets ratio about 1.25, not 1.4375. Still above 1.
  - **No-gos (agreed):**
    - re-rooting at y ∈ Y_unbal (a constraint, not a kill);
    - twin-quotient rank + trace;
    - robust Thm 1.1 cut (η ≥ Δ^{−2} only);
    - C_{2t+1} stability. Every balanced level-t edge closes about Δ²/4 cycles C_{2t+1}, through twins too, so M3 has the full ≈ Δ^{t+2}/8 per vertex. My own count before reading Neon's agreed.
  - **Net for target (2): partial.** Clean (uniform, C₄-free) global lifts and minimal-slack small-p routings are excluded. Routings with O(ε) slack and non-uniform or C₄-rich pools survive.
- **14.7 (18:45 PT): capped search outcome (target 3) and the round-14 bottom line.**
  - **Search (NEGATIVE, no hit).** Artifacts are in scripts/lat2t/search14/ (README, scripts, logs).
    - Cayley graphs. We minimised incompatible pairs over S for each group. Best incompatible-pair fraction per Δ:
      - Δ = 6, 11 groups of order 436–610: 0.185 (Z₃₁⋊Z₁₅); Z₆₁⋊Z₁₀ gives 0.312.
      - Δ = 7: S₅×Z₆ 0.163, S₆ 0.178, Z₉₇⋊Z₈ 0.215, S₅×Z₈ 0.296.
      - Δ = 8: S₅×Z₁₀ 0.217, Heis(11) 0.243.
      - The other rerun families (AGL(1,29/31/37), PGL(2,7)×Z₃, PSL(2,13), PGL(2,11), SL(2,11), PSL(2,11)×Z₂) hit the 2400 s cap and produced no output. That is untested, not negative.
    - Non-bipartite SA:
      - (6,440): 192,143 incompatible pairs left; the peeled clique H has 49 edges (ratio 0.038).
      - (6,480): 269,522 left; H = 52 (0.040).
      - (7,700): 688,471 left; H = 72 (0.030).
      - (8,1040): hit the 1200 s cap and produced no output.
    - **Reading.** Generic Cayley or random Δ-regular graphs sit about 16–30 % of pairs away from a full clique. SA from random starts does not approach even ratio 5/9 (the W(q) level). These graphs are far from the structured extremal regime, so the search gives no evidence either way about the existence of ratio > 1 at t = 4. Any hit must contain C₉ (Cambie et al. Thm 7). A meaningful next search would seed with structured lifts (PG/TD Escape A/B pools) rather than random starts.
  - **Round-14 bottom line.**
    - (1) **Not achieved as stated.** The general-δ L¹(σ) bound is false relative to the known constraints (the M-rep deficit collar). Proved instead:
      - partial Theorem C″ (Thm 1.3): H_exp + piece floor + pointwise ζ ≤ C_ζε^{1−θ} ⇒ c_t ≈ 2^{−14t/15} (D_max = O(1)) or 2^{−20t/21}, beating 2^{−t} [round-17 label: CONDITIONAL on (P), and (D) for non-regular H];
      - this is not expander-only. The missing constraint is to exclude a deficit collar.
    - (2) **Partial.** Thm 2.3 kills clean uniform C₄-free global lifts for Δ > 2r⁵ (t = 4). Thm 2.2, with the added lateral-A₂ hypothesis, kills minimal-slack small-p routings. Escapes A and B survive. The M3 target ratio is corrected to about 1.25 at r = 8.
    - (3) **Negative** (above).
    - **Audit.**
      - Thm 1.3: proved after two fixes.
      - Thm 1.4: (1) proved and strengthened to Δ > r³; the large-t exclusion in (2) is retracted.
      - Thm 1.5: proved and sharpened.
    - **No new verifiable claim beyond the verified 2^{−t} bound.** All new results are conditional or partial.

## LOG (round 15; started 18:46 PT 2026-12-06)
Plan, in the order given:
(1) attack the deficit collar directly: find a genuine constraint that forbids it, or show the method's limit; agy peer-reviews whatever is claimed;
(2) a structured t = 4 search seeded by Escape A and Escape B lifts;
(3) finish the capped-out Cayley families;
plus an agy review of the Thm 1.3–1.5 fixes.
One agy session (neon24, interactive), with tasks R1 (fixes review) and R2 (collar review).

- **15.1 (19:02 PT): the collar attack, in notes/COLLAR_15.md.**
  - **New genuine constraints (PROVED):**
    - Lemma 15.1 (closure): an H-neighbour of z' ∈ R_t(u) ∩ S lies in R_{t−1}(u) or in Heavy_u. Hence |R_t ∩ S| ≤ ζ_uΔ^{t−1} + O(K_ωε'_u + tε)Δ^{t−1}.
    - Lemma 15.2 (coverage): Ball_{t−1}(a) ∪ Ball_{t−1}(b) is a vertex cover of H for every H-edge ab.
    - Thm 15.3: if R₁(u) ⊆ S and the rc-edges are in H, then e_{R,Rt}(u) ≤ (¼ + o(1))ζ_uΔ^t (modulo a walk-weighted deficit term 𝔇_u). So the Prop 1.1 ζ-channel drops from ¼ζ_u to (1/16)ζ_u.
    - Thm 15.4: in general, only e_{R,Rt} ≤ (1 − Θ(1/t))ζ_uΔ^t, via Alon–Hoory–Linial.
  - **Leak channel (PROVED):** coverage forces ≥ ¾ of the R-walks to leak into A_t. Those leaks feed the second ζ-linear channel −Σr_uδ_u in Prop 1.1, so the ζ-mass moves rather than disappears.
  - **Scaling no-go (PROVED relative to the listed constraints):** M-rep_κ (collar deficit × κ) passes every listed constraint, and κ = 4 suffices against Thm 15.3. **Corollary 15.5:** no per-root inequality of the form Σ_Bδ² ≤ (Kε + cζ_u)Δ^{t+1} with an absolute c > 0 can kill the collar. A kill needs either o(ζ) saturation, or a *two-root decorrelation* (1/(Δ|S|))Σ_Γ d_U√ζ = o(√(ρε)).
  - **Actual-graph realization:** NOT ruled out. Such a graph would give ratio (3/2 − ε), so it would be a counterexample to the Cambie et al. (1+o(1))Δ^t conjecture. Building one is therefore equivalent to finding a counterexample to an OPEN conjecture, which is unlikely but not excluded. (Wording corrected in round 16.)
  - **HEURISTIC:** "non-S corridors" (R₁(u) ⊄ S) let one deficit edge feed Θ(Δ^{t−2}) collar roots, so Lemma DS cannot price the R-structure. This is exactly the hypothesis of Thm 15.3.
  - **Status:** decisive *negative for per-root methods*. The collar is not killed. Sent to agy as R2.
- **15.2 (19:04 PT): agy R1, a review of my 14.1 fixes to NEON_E934_22 Thms 1.3–1.5** (notes/neon24/R1.md).
  - I accept the following after spot re-derivation:
    - **1.3(2)(a):** the algebra is correct, but "Ω(1), so the exclusion stands" is a **GAP**. Err_non-C is not o(1) from the rooted budgets (lateral edges inside Lemma 2.2 allow ≥ 0.01), and ω = O(ε) needs ζ_{u₁} = O(ε), not just u₁ ∈ Γ.
    - **1.3(2)(b):** my added regularity hypothesis is **WRONG** as a fix: insufficient (C₂→A₁ extra parents, C₂→R₁, P→R₂) and not chargeable to Err. It is also unnecessary: keeping (1 − α_B − α_E) + ½α_B gives η̄_c + γ + Err ≥ min(γ/(2ω), ¼) unconditionally.
    - **1.3(3) at t = 4:** my "PROVED" is **WRONG**. I re-derived the minimisation of F(b,y) = 1 − b/2 − y + y²/(pα_Y) over b + y ≤ 1 − p/Δ. The stated bound holds iff pα_Y ≥ 4(1 − p/Δ); otherwise min F = ½(1 + p/Δ) − pα_Y/16. This covers PG/TD (p = Δ/r) and p = √Δ, but not small pα_Y (counterexample at p = 1, α_Y = 1). The general t is still a SKETCH.
    - **1.4:** the supplied step and (1) with its strengthening stand (minor fix). The sphere inequality stands.
      - **My retraction of 1.4(2)'s large-t exclusion was WRONG.** In SQRT_FREE (B5), the 2(t−1)ε in d₂ is the Δ′-vs-Δ conversion (t−1)/Δ ≤ 2(t−1)ε, so κ(u) ≤ (t−1)/Δ + 648ε at ζ_u = 0.
      - This restores the exclusion of maximal-quotient collapse s = O((Δ/r)^{t−1}) for t ≥ 327 (taking r = 1/(2ε)) and Δ ≫ tr.
      - My caveat: with Prop 2.4(1)'s ε ≈ 2/r, the threshold rises to t ≳ 1300. It is still a valid large-t exclusion.
    - **1.5:** the step-2 sharpening and the step-3 upper bound are PROVED-CORRECT. The overall "PROVED" is a **GAP**: O(ε) needs ζ_{u₁} = O(ε), else O(ε′_{u₁}). There are also three minor proof bugs (z′ = z backtracking, A₃∖S, R₂→A₃ edges), all fixable.
  - **Net:** the robust-subclass exclusions are weaker than I recorded in 14.1.
    - Thm 1.3(3) holds only for pα_Y ≥ 4(1 − p/Δ).
    - Thms 1.3(2) and 1.5 need ζ_{u₁} = O(ε) at the root.
    - Thm 1.4(2) is restored for large t.
- **15.3 (19:30 PT): agy R2 (review of COLLAR_15 §1–5, in notes/neon24/R2.md) and my addendum COLLAR_15 §6.**
  - **I accept from R2:**
    - Leak-channel remark: WRONG. The real (C-leak) mechanism is r_u ≈ Δ concentrated on ζ_uΔ^{t−1} vertices with w_u = 1.
    - "κ = 4": WRONG. Sharp cone-overlap keeps φ_U, so M-rep at κ = 1 violates it by 10/3, and the collar needs κ ≥ 13.3 (stacked) or 178 (uniform). Both still pass DS (κ ≤ 1012).
    - Thm 15.3 has three fixable bugs, and 𝔇_u is removable via BFS-tree walks.
    - Thm 15.4's e-form is a GAP.
    - The non-S corridor is REAL: σ = 0.81 at |E_port| ≈ 1.09εΔ|S|.
  - **New (PROVED):**
    - Thm 15.6 (agy; I re-derived it): Lemma-B crowding at good roots r ∈ R₁(u) gives e_{R,Rt}(u) ≤ η_uζ_uΔ^t, with η_u = O(K_ω(ζ_r + ζ_u) + tε). So (C-R) is o(ζ_u).
    - Thm 15.7 (mine): the same crowding with Y_λ = {r_u ≥ λΔ}, λ = √ζ_u, gives Σ r_u² ≤ (η_u + 2√ζ_u)ζ_uΔ^{t+1}. So (C-leak) is also o(ζ_u).
  - **Conditional Thm 15.8:** M-rep-type collars are excluded asymptotically if every collar root u has R₁(u) ⊆ S_good (G1) and the (w−m) channel is O(tε)Δ^{t+1} (G2).
  - **Remaining gaps:** G1 (corridor-fed collars, shown consistent with DS/F1/F2) and G2 (the ζ-part of L1(e)). Sent to agy as R3.
- **15.4 (19:49 PT): the capped-out Cayley families are finished (target 3). NEGATIVE.**
  - **Root cause:** these families never ran in round 14, because of a bug. The family-list argument was split on ',' and every name with a comma, such as 'AGL(1,29)', was broken. The fix is a ';' separator, so no extra pruning was needed. I reran them with 320 s per family under ulimit -v 4 GB (scripts/lat2t/search15/).
  - **Best incompatible-pair fraction over S:**
    - Δ = 7: AGL(1,29) 0.206, AGL(1,31) 0.262, PGL(2,7)×Z₃ 0.307.
    - Δ = 8: PSL(2,13) 0.178, PGL(2,11) 0.250, SL(2,11) 0.237, AGL(1,37) 0.247, PSL(2,11)×Z₂ 0.258.
  - No family comes near a full clique. With round 14, all 25 runnable listed Cayley families (SL(2,7)×Z₂ skipped as out of degree range) at Δ = 6, 7, 8 are now done, best 0.163 (S₅×Z₆).
- **15.5 (20:01 PT): agy R3 (notes/neon24/R3.md) and COLLAR_15 §7.**
  - **G2, the (w−m) channel, is KILLED (PROVED).** This gives a G2-free Prop 1.1: the collision mass shrinks a = |A_{t−1}^S|/Δ^{t−1}, and that exactly pays for it. I re-derived the key identity, the decomposition, the δ_a bound and the pointwise inequality. Agy ran 12,693 exact checks with 0 violations.
  - **Hence Conditional Thm 15.8 needs only G1**, i.e. R₁(u) ⊆ S_good on collar roots.
  - **Corridors:** depth 1 and depth 2 are killed for (C-R) (PROVED). Sublinear depth is a SKETCH.
  - **Full-depth corridor-fed collars survive** at constant saturation. The bounds are d̄(B_u*) ≤ 0.891Δ, and σ_corr ≤ 1 − 1/(4√R_DS) (universal DS pricing).
  - **C″ chain (agy; not re-derived by me):** under G1 with ζ* ≤ 2^{−t/5}, plus D_max = O(1), the piece floor and H_exp, it closes at 2^{−14t/15}. This weakens Thm 1.3's global ζ-cap to a cap on R₁(u) only.
- **15.6 (20:01 PT): structured search seeded by Escape A and Escape B at t = 4 (target 2). NEGATIVE.**
  - **Method:** a new Z_m-voltage-lift search with mixed fibre sizes (scripts/lat2t/search15/lift_search.py). The group action reduces the incompatible-pair count to one representative edge per orbit.
    - The score was checked exactly against brute force on 6/6 lifts.
    - Positive control: at Δ = 3 it finds a full clique of ratio 5/9 (the W(2) level) in 40 iterations.
  - **Seeds:**
    - A: two-scale biregular pools, i.e. 1/3 of the fibres at half size.
    - B: K_{2,2} twin bridges from voltage pairs {g, g + m/2}.
    - AB: both.
    - R: random-voltage control.
  - **Runs:** 32 runs at Δ = 5, 6, 7, 8 with N ∈ (2Δ³, 2.5Δ³], so a full clique would have ratio 1.02–1.22. Each run had 240 s, under ulimit -v 4 GB.
  - **Results:**
    - Best incompatible-pair fractions: Δ = 5: 0.212; Δ = 6: 0.178; Δ = 7: 0.209; Δ = 8: 0.193.
    - Peeled true cliques reach ratio ≤ 0.096.
    - The escape seeds perform no better than the random control (A/B/AB vs R within noise).
  - **Also (PROVED, elementary):** the vertex cover Ball₃(a) ∪ Ball₃(b) bounds every 4-clique by 1 + 2Σ_{k=1}^{4}(Δ−1)^k edges. That is 61 at Δ = 3 and 241 < 256 at Δ = 4, so ratio > 1 at t = 4 is impossible for Δ ≤ 4. Δ = 5 is the first open case, with a cap of 681/625 = 1.09.
- **Round-15 bottom line.**
  - (1) The collar is NOT killed, but it is sharply narrowed by genuine distance-t constraints. All shallow-fed collars are excluded (Thms 15.6, 15.7 and the G2 kill). What survives is a full-depth corridor-fed collar. A realization in an actual graph is not ruled out. It would be a counterexample to the open Cambie et al. conjecture, so it is unlikely (wording corrected in round 16).
  - (2) Escape A/B search: negative.
  - (3) Cayley families: done, negative.
  - **Audit of the Thm 1.3–1.5 fixes (agy R1):** several of my 14.1 verdicts were corrected (see 15.2). Notably, Thm 1.4(2)'s large-t exclusion is restored, and Thm 1.3(3) is restricted to pα_Y ≥ 4(1−p/Δ).
  - **No new verifiable claim beyond the verified 2^{−t} bound.**

## Round 16
- **16.0 (20:07 PT): wording correction.** "Realization in an actual graph is impossible / ruled out" was a logic error. The upper clause of the Cambie et al. conjecture, h_t ≤ (1+o(1))Δ^t, is OPEN for t ≥ 4 (at t = 3 it is false, per Kumar–Mohar–Pragada 2026; round-17 correction, LIT_17). So for t ≥ 4 a collar graph at ε → 0 would be a counterexample to it. Building one is therefore equivalent to finding a counterexample. That makes it unlikely, but it is NOT ruled out. Fixed in 15.1, the round-15 bottom line and COLLAR_15 §4/§7 (commit e386250).
- **16.1 (20:07 PT): R3(d) independently verified line by line (target 1). It HOLDS.** It is recorded as **Theorem 16.1, a VERIFIED CONDITIONAL THEOREM**: under G1 (ζ* = 2^{−βt} on R₁(u)) plus D_max = O(1), the piece floor and H_exp, with NO ζ-cap on Γ, the C″ chain closes at ε ≪ poly(t)^{−1} 2^{−max(1−β/3, 14/15)t}. For β ≥ 1/5 this is 2^{−14t/15}.
  - (iii) enters Thm 1.3 only at C3 Term 1, via the pointwise ‖E_x‖². That is replaced by M‖E‖_F² = O(Mtε), at a cost of t² in M.
  - (iii) also enters the ζ-term of Thm 1.2(2). That is replaced by the per-root G1 bound, then CS (Term 1) and Hölder (4, 4/3) (Term 2).
  - Added fix: roots violating Lemma A's side condition contribute O(ε) via the trivial bound.
  - Exact checks: 25,152 (sympy exponent algebra for all branches, plus exact rational inequality steps, plus the 1,281-point threshold grid), 0 failures. See notes/V16_CHAIN.md and scripts/lat2t/r16/.
  - **Remark 16.2 (new):** an averaged G1 (G1-avg′: Σ_{S_ok} ζ² + e(Γ, B_*)/Δ ≤ ζ* ε|S|) suffices, by the same CS step. This reduces target (2) to a deficit second-moment bound plus a Γ-to-corridor edge bound.
- **16.2 (20:12 PT): the small-Δ bound is written up and formalized in Lean (target 3).** It is in notes/SMALLDELTA_16.md and lean/Mathproofs/Combinatorics/Erdos934SmallDelta.lean (255 lines, no sorry, standard axioms only).
  - Every clique in L(G)^t has |E| ≤ 1 + 2Σ_{k=1}^{t}(Δ−1)^k, proved via BFS layers |L_k| ≤ 2(Δ−1)^k.
  - Hence at t = 4, ratio ≤ 1 for Δ ≤ 4, with strict inequality for 2 ≤ Δ ≤ 4. Δ = 5 is the first open case, with cap 681/625 ≈ 1.0896.
- **16.3 (20:31 PT): agy R4 review of V16. Thm 16.1 is DOWNGRADED.** Agy found two pre-existing gaps, which I checked against the sources and accept:
  - **(P):** Σ_𝓕|K| ≤ C_L 2^t tε|S| does not follow from Lemma P for overlapping pieces from different roots (NEON_E934_23 L186).
  - **(D):** the non-regularity term Δ_{t−1} in C3 Term 3 was dropped (L202).
  - **Consequences:** NEON_E934_23 Thm 1.3 and the "ρm ≤ 2^t tε" uses in NEON_E934_21/22 are now conditional on (P). Thm 16.1 becomes 16.1′, conditional on (P) + (D) + G1. The verified 2^{−t} (LATERAL_2T) is unaffected, since its Lemma 4.3 is per root with no multiplicity.
  - **Remark 16.2:** the averaged and d_U-weighted G1 are PROVED. G1-avg′ is fixed by splitting b̃ before CS. The G1 requirement reduces to the corridor functional 𝔅. See V16_CHAIN.md (post-review) and notes/neon24/R4.md.
- **16.4 (20:36 PT): t = 4, Δ = 5, a targeted exhaustive check over circulants (target 4). NEGATIVE.**
  - **Necessary condition.** A clique with more than 625 edges needs n ≥ 251 vertices. Every member e must also have |N₄(e)| ≥ 626, where N₄(e) is the set of edges with an endpoint within distance 3 of e.
  - **Family.** All 5-regular circulants C_n(±s₁, ±s₂, n/2) with even n ∈ [252, 400]: 995,650 graphs, each checked over its 3 edge orbits (scripts/lat2t/r16/circ/).
  - **Result.** The maximum |N₄(e)| is 158 (at C_252(1, 8, 126)), against the 626 required. So no circulant even comes close; abelian 4-cycles cap the ball.
  - **Exhaustive SAT for general G is out of reach.** It would need ≥ 251 vertices and ≥ 626 edges, with every edge-ball at least 92% Moore-full: 626 of the 681 possible edges within L-distance 4, so the depth-3 BFS from each edge is almost a tree. A rigorous refinement of the 681 count is delegated to agy R6 (pending).
- **16.5 (20:44 PT): attack on G1 / full-depth corridors (target 2), with agy R5 (notes/neon24/R5.md) and my verdicts.**
  - **Thm R5.2 (spectral corridor bound): PROVED. I re-derived every step.**
    - *Statement.* For ANY corridor graph K_corr ⊆ B_*, with entry vector a, exit vector c, and a + c + deg_K ≤ Δ pointwise:
      σ_corr ≤ c_k √R_DS, where c_k = (2/(k+2))(k/(k+2))^{k/2} < 2/(e(t−2)) and k = t−3.
    - *Proof outline.* From D = diag(p_a+p_c) ⪯ I ∓ P one gets ‖D^{1/2}P^kD^{1/2}‖ ≤ sup_{|λ|≤1} |λ|^k(1−λ²) = c_k. Then CS applies with ‖p_a/√D‖² ≤ Σp_a and ‖p_c/√D‖² ≤ Σp_c.
    - *Overlap case.* When entry and exit sets overlap, the bound gains a factor 2.
    - **Cor R5.3 (PROVED):** for pure non-S corridors (|E_port| ≤ (K₃+K₅t)εΔ^t, by Lemma DS), 𝔅_walk ≤ O(t^{−1/2})ε|S|. So constant-saturation M-rep_κ collars with non-S corridors are excluded for large t: they need κ ≥ Ω(t), against κ ≤ 1012. The same holds for high-deficit S-corridors when ζ* ≫ t^{−2}.
    - **This is the first genuine constraint on non-S / high-deficit vertices in this line.** It gains only poly(t), not 2^{−Ω(t)}.
  - **Thm R5.1 (layered corridors): PROVED for globally layered corridors.** The bound is σ ≤ √R_DS · 2^{−(t−2)}, via edge-transfer operators with ‖T_i‖ = max√(d⁻d⁺) ≤ Δ/2. I verified it.
    - *Caveat (mine):* per-root geodesic layerings differ from root to root. Applying the theorem root by root would count port edges with cross-root multiplicity, so it does NOT kill general corridors.
    - It also corrects R3 §(c)2's layered saturation, which was valid only at t = 4.
  - **Thm R5.4 ("deletion impossibility"): the mathematics is correct, but agy's label "PROVED IMPOSSIBLE" is an OVERCLAIM (the same logic slip as 16.0).**
    - *What it proves.* Delete edges from any (3/2 − ε/2)Δ^t clique. The result is a (3/2 − ε)Δ^t clique with Σζ² = Θ(ε)|S|, e(Γ, B_*) = Θ(εΔ|S|), and unweighted 𝔅 = Θ(ε)|S|.
    - *What follows.* A second-moment or edge-count lemma of type (b) would imply that no (3/2 − ε/2)Δ^t clique exists. Such lemmas are therefore at least as hard as the target itself (circular), not impossible.
    - *Correct conclusion.* The right intermediate target is the walk-saturated functional 𝔅_walk = Σ_Γ (d_U/Δ) b(u), not unweighted 𝔅 or Σζ².
  - **Model M-mix (agy; model consistency only, not a graph): SURVIVES.**
    - *Construction.* An unlayered girth-2t expander corridor in V(G)∖S, with exit rate 1/(t−2) and R_DS = 10.
    - *Behaviour.* It sustains σ_corr = e^{−1.1}/(t−2), 𝔅_walk = Θ(t^{−1})ε|S| and α = Θ(t^{−1/2})2^{t/3}ε.
    - *Checks.* It passes DS, F1, F2, Lemmas A/B, 15.1–15.2, Thms 15.6–15.7, the G2-free Prop 1.1, C3, C4, Thm 1.2, Lemma P and R5.2, at t = 60, 120, 200.
    - **So the c = 1/3 barrier survives every proved constraint up to poly(t).** Breaking it needs a constraint separating true u-geodesics through an unlayered expander from generic NB walks.
  - **Outcome for target (2):** a genuine polynomial kill of constant-saturation corridor collars (R5.2/R5.3), but no exponential kill. The method limit is now explicit (M-mix).
- **16.6 (20:50 PT): VERIFIABLE CLAIM. At t = 4, ratio > 1 is impossible for every Δ ≤ 5.** This comes from agy R6 (notes/neon24/R6.md), independently verified by me (SMALLDELTA_16.md addendum, check_r6.py).
  - **Thm R6.1:** |E| ≤ j + ΔΣ_{r=1}^{t−1}(Δ−1)^r + ½j(Δ−1)^{t−1}. It is proved by the single-root F2 argument with exact collision cancellation, and gives 585 < 625 at (4, 5).
  - **Thm R6.2:** odd-j LP certificates give **572 = 0.915·5⁴**.
  - **Checks:** 5,099 brute-force cliques, 0 violations, 28 tight cases.
  - **Literature:** R6.1 matches the "exact maximum" stated, without a separate proof, after Cambie et al. Prop. 13. Their proved bound, 637.5, does not close Δ = 5.
  - **Next case:** Δ = 6 (cap 1311 vs 1296) is the first open case. It needs multi-root counting, since the single-root maximum is attained for even Δ.

## Round 17
- **17.0 (20:52 PT): C′ does NOT depend on (P) or (D).**
  - **Theorem C′** (expander + H_mass, the 11 certified t values) **does NOT depend on (P) or (D).** I checked every input of COND_2T3_PACKET §2 and Appendix A.1–A.7:
    - Its only small-piece input is the *hypothesis* H_mass. That is a per-root union bound, and the pieces of one L₁(v) are disjoint, so no cross-root multiplicity can arise. It enters only as K_ψtε in ψ̄ (A.7).
    - A.1, the low-degree small components, is a per-root bound.
    - Lemma 6.4 is used only to show insufficiency, and C3 is not used at all, so (D) cannot enter.
    - ζ is general throughout, via the LATERAL_2T inputs at cap ζ_Γ.
    - Its labels are unchanged: conditional on H_exp + H_mass, numerically certified at t ∈ {10, 20, 30, 40, 50, 60, 80, 100, 120, 150, 200}, with the all-t asymptotic a SKETCH.
  - **Affected claims, now relabelled CONDITIONAL on (P):**
    - NEON_E934_23 Thm 1.3. It is also conditional on (D) for non-regular H.
    - V16 Thm 16.1′.
    - NEON_E934_22 Thm 3.3(1) (the zero-δ 2^{−5t/6}, via Lemma 4.3) and Thm 3.3(3); the latter also assumes ζ ≡ 0.
    - The ρm ≤ O(2^t ε) bound via Lemma 2.2 in NEON_E934_22 §3(a).
    - The NEON_E934_21 combined C3 + C4 + Lemma 4.3 theorem, and CROSS_ROOT's α ≤ O(2^{t/3}t^{8/3}ε) for general graphs.
  - **Unaffected:**
    - Theorems C3, C4 and 3.2 themselves, NEON_E934_23 Thm 1.2 and Lemma 1.1, and the model evaluations.
    - The verified LATERAL_2T 2^{−t} headline, which is per root.
  - Banners were added to NEON_E934_21/22/23, CROSS_ROOT and COND_2T3_PACKET. The inline labels in this LOG at 12.x/14.x were fixed. A PR-body status section was added.
- **17.1 (21:11 PT): Lean formalization of R6.1 (585) and R6.2 (572) is DONE.** It lives in lean/Mathproofs/Combinatorics/Erdos934SmallDelta.lean (1,300 lines). Everything compiles with no sorry, and the only axioms are propext, Classical.choice and Quot.sound.
  - **`e934_root_bound`** is the general certificate theorem for all t = n + 2.
    - Hypotheses: a root v of maximum H-degree j, and weights (y, α, γ) satisfying:
      - y ≥ 0;
      - y_a + y_b ≥ 1 whenever a + b ≥ j;
      - y_k(j − m) ≤ αk + γ·max(0, k − m);
      - α ≥ 0 and 0 ≤ γ ≤ 1.
    - Conclusion: |E| ≤ j + ΔΣ_{r=1}^{t−1}(Δ−1)^r + αj(Δ−1)^{t−1}.
    - Proof structure:
      - BFS layers, with geodesic counts e934P and per-u rising counts e934W;
      - the F2 lemma, via the rising-walk lemma;
      - the per-vertex certificate step, and the Δ_coll cancellation through a level-t−1 charge e934T.
  - **`e934_t4_le_585`** uses the R6.1 weights (α = ½, γ = 1) to give |E| ≤ 585 at t = 4, Δ ≤ 5.
  - **`e934_t4_le_572`** uses the R6.2 LP certificates to give |E| ≤ 572, |E| ≤ Δ⁴, and |E| < Δ⁴ for Δ ≥ 2.
  - The clique hypothesis is the full pairwise condition: for all distinct f, f′ ∈ E there are endpoints joined by a walk with length + 1 ≤ 4.
  - **Build cost:** `lake build Mathproofs.Combinatorics.Erdos934SmallDelta` takes 21 s. I did **not** wire the file into the Mathproofs/Combinatorics.lean aggregate. That aggregate's other 5 modules have no built oleans, so the incremental build is not cheap.
  - **Disk-gate note:** /workspace had only 7 GiB free during the final module build, below the 17 GiB gate; /var/tmp had 105 GiB. The build wrote about 11 MB. No further Lean jobs were run on /workspace.
- **17.2 (21:14 PT): literature check done (notes/LIT_17.md).**
  - **585** equals CCJK's own Prop 13 bound (their remark after Prop 13). **NOT new.**
  - **"Δ ≤ 5 closed at t = 4"** is an immediate corollary of that bound. **Not new** (folklore-level, not stated explicitly anywhere found).
  - **572** (the R6.2 LP refinement) **appears new.**
  - **Correction to rounds 15–16:** KMP (arXiv 2607.02698) disproved the CCJK t = 3 conjectures, including the upper asymptotic clause at t = 3 (liminf h₃/Δ³ ≥ 253/225). The upper clause is open only for t ≥ 4, so "equivalent to a counterexample" applies for t ≥ 4 only.
  - **VERIFIABLE CLAIM:** CCJK Prop 13 / R6.1 at (3, 4) gives |E| ≤ 70, so h₃(4) ≤ 71 directly. With KMP's O₄ (re-checked: scripts/lat2t/r17/o4.py) this gives h₃(4) = 71, and R6.1 is tight at (3, 4). The Lean corollary is queued behind the disk gate.
- **17.3 (21:16 PT): 't ≥ 4' wording fixed.** LOG 16.0 and COLLAR_15 §4/§7 now say the 'counterexample to an open conjecture' reading applies for t ≥ 4 only, because the t = 3 upper clause is false (KMP 2026). The COLLAR_15 parenthetical 'known constructions have ratio ≤ 1' was also corrected.
- **17.4 (21:19 PT): R7, closing (P) and (D). Agy (neon26) analysed both; I reviewed the result (notes/neon26/R7.md).**
  - **(P): NOT closed.** Gap (P) stays a GAP. Thm 1.3, Thm 16.1′ and the general uses of ρm ≤ O(2^t tε) in NEON_21/22 stay **CONDITIONAL on (P)**.
    - **Multiplicity route fails.** Bounded root-degree only caps m(x) by b_max·Δ^{t−1}: distinct pieces containing x have disjoint root sets, but nothing better follows. Agy's model M-ov has collision walks shared by Ω(m) pieces. That rules out the multiplicity and disjoint-witness routes *relative to the listed constraints*.
    - **Labelling correction:** agy labelled raw (P) "FALSE". That is an overclaim; the model shows only that (P) does not follow from the constraints we have. I relabelled it as a GAP / method limit.
    - **A weaker sufficient condition (agy, plausible; NOT independently re-derived by me):** bounded walk-overlap μ_walk ≤ poly(t) would restore Σ_F|K| ≤ O(μ_walk·2^t tε)|S| with no exponent loss.
    - **Union-bound bypass, Prop R7.1:** it gives α ≤ O(2^t t³ε^{(3−θ)/2}). That only closes at ε ≪ 2^{−10t/(3(3−θ))}, i.e. 2^{−10t/9} at θ = 0, which does **not** beat 2^{−t}. I checked this exponent algebra by hand and it is correct.
  - **(D): closed only under extra hypotheses.** It is NOT closed unconditionally.
    - **Exact identities (I verified them independently: scripts/lat2t/r17/verify_green_r7.py, 480 exact integer-matrix checks on random non-regular graphs, 0 failures):**
      - the non-regular NB recurrence W_k = AW_{k−1} − (D_H − I)W_{k−2}, checked against brute-force walk counts;
      - Green's formula Δ_k = q_k(A) − W_k = −Σ_{j=0}^{k−2} U_j(A)ΛW_{k−2−j}, where Λ = ΔI − D_H.
    - **Tree operator bound:** ‖U_j(A_T)‖ ≤ (j + 1)(Δ − 1)^{j/2} on trees of max degree ≤ Δ. I checked it on 200 random trees.
    - **Regime D1 (local girth ≥ 2t − 5 at the roots in U, any ζ):** ‖Δ_{t−1}Z̃‖_F² = O(Mt⁵ε)Δ^{2t−2}. I checked the localisation step (girth ≥ 2t − 5 makes B_{t−3} minus the edges inside N_{t−3} a tree) and the Δ^{t−1} scaling by hand. **PROVED** under that added hypothesis, with no exponent loss in Thm 1.3 or Thm 16.1′.
    - **Regime D2 (D_max = O(1) plus global ζ_max ≤ 2/t³):** agy's Neumann-series argument. Status: SKETCH-CHECKED. I did not re-derive its constants.
    - **Without either hypothesis it stays a GAP.** Agy's K_{Δ/2,Δ/2} blocks in S∖Γ give an obstruction to the method.
  - **Net:** Thm 1.3 and Thm 16.1′ remain conditional on (P). (D) can now be discharged by adding girth ≥ 2t − 5 near U (or D_max = O(1) plus ζ_max ≤ 2/t³) to the hypotheses.
- **17.5 (21:20 PT): Δ = 6 at t = 4, my own work (notes/DELTA6_17.md).**
  - **PROVED:** |E| > 1296 forces j = 6. The R6.2 certificates give ≤ 1223 for j ≤ 5.
  - **PROVED (hand, from the equality analysis of R6.1):** |E| ≤ 1310. Equality at 1311 would force a distance-regular graph with array {6,5,5,5; 1,1,1,3} on 437 vertices. That graph cannot exist: its 8-cycle count would be 163875/4, and its eigenvalue multiplicities are not integers (script and log are in scripts/lat2t/r17/).
  - **Δ = 6 stays OPEN** (1310 vs 1296). Closing it needs a stability argument.
- **17.6 (22:56 PT): checkpoint.** neon26 is still working on R8 (Δ = 6 multi-root, plus the per-j LP); there is no work/R8.md yet. At 22:17 PT I asked it to write up what it has. Nothing from R8 is recorded until I have verified it independently. The disk gate is still in force (/workspace has 6.9 GiB free), so no Lean has been run.
- **17.7 (23:04 PT): neon26 R8 output imported (notes/neon26/R8.md, scripts/lat2t/r17/verify_r8.py). UNVERIFIED.** Agy claims two results: |E| ≤ 1306 unconditionally, and ≤ 1296 for 6-regular graphs of girth ≥ 8. I have not verified either; do not cite them until 17.8.
- **17.8 (23:06 PT): first round of independent checks on R8.**
  - **(ID) holds (Lemma R8.2a).** I wrote my own checker from the stated definitions (scripts/lat2t/r17/id_check.py, which does not use agy's code). It runs on random graphs with Δ(G) ≤ 6, random H ⊇ star(v), and γ ∈ {5/8, 3/4, 1}. All exact checks agree: 1125/1125 in the seed-1 run, and the seed-2 run is in id_check.log.
  - **Nonnegativity holds.** I re-derived it by hand: s_γ ≥ 0 by exact grid check, ov_γ ≥ 0, S_F2 ≥ 0 by F2, and F2 itself (k(x) + k(y) ≥ 6) from the L-distance rule. I also rechecked the R8.2 local costs (86, 43.5, 21, 16, 4.5, 11.25) by hand.
  - **agy's verify_r8.py passes** on rerun (16638 exact checks; output in verify_r8.log).
  - **The core mechanism checks out.** I re-derived it by hand: in the extremal structure, each class K_r is a cubic bipartite graph of girth ≥ 8, so the Moore bound gives s_r ∈ {0} ∪ [30, ∞), which is incompatible with Σ s_r = 250 being spread evenly over 10 classes. That gives ‖E_good‖² ≥ N(300 − N)/5 ≥ 2500. The multi-root side bounds the deviation of a_all from 50 by the slack at the neighbouring roots.
  - Still to review: the R8.3 Step 1/3 charging constants and the completeness of the R8.4 profile enumeration.
- **17.9 (23:09 PT): second round of independent checks on R8.3.**
  - **The P_0 Gram values and the norm formula are correct.** My own sympy computation (p0_check.py) gives norms² of 0, 0, 6/5, 9/5, 6/5, 0, 0. It also gives Z_a·Z_b = −1/5 and an E_Q Gram of 6/5, −3/10 and 1/5, and confirms the ‖P_0 D‖² formula.
  - **One allocation in Step 2 is flawed, but the bound survives.** agy's S_F2 credit for T ≤ 4A (q(y_k − ½) given to each k ≥ 3 endpoint) can over-credit edges whose other endpoint has k ≤ 2. However, T ≤ 4A holds with no credit at all: max q/c_tot = 4 (t_check.py).
  - **Re-derived by hand and correct:**
    - Lemma R8.3b: the cubic Moore and C_6 count, and the C4-free path-disjointness.
    - Step 1: the S_clean charging ratios 10, 10/3 and 160/9, and the potential signs on R_4 edges.
    - Step 2: f ∈ {0, 1} from c_6 = 0, so w = k on S_clean.
    - Step 3: the sign split and the Σ_v b ≤ Σ ℓ_3 ≤ L_3 step.
    - Step 4: Minkowski, and the piecewise maximisation over P_s in 5e.
  - **Not independently re-derived:** the row-sum bound on c_2 (e_lat(e_lat − 1)), and the exhaustiveness of R8.4's 2412-profile enumeration (I have only rerun the script). Lemma R8.3c is checked by agy on a 12-lift of PG(2,5); its proof sketch reads correctly.
  - **Status:** |E| ≤ 1306 at (t, Δ) = (4, 6) is PROVED, modulo the c_2 row-sum item. R8.4 (6-regular, girth ≥ 8 ⇒ ≤ 1296) is computer-verified and its enumeration is partly reviewed. Δ = 6 stays OPEN in general (1306 vs 1296).
- **17.10 (23:10 PT): closing round 17.**
  - **c_2 row-sum bound: checked.** The bound Σ_v c_2(u, v) ≤ e_lat(e_lat − 1) holds: each ordered lateral 2-path gives at most one walk, and the number of cherries is at most C(e, 2). With this, **Thm R8.3 (|E| ≤ 1306 at (4, 6)) is PROVED, independently reviewed.**
  - DELTA6_17 now carries a banner pointing to it.
  - The PR body is updated, and the PR is still a draft.
  - neon26 printed R7-DONE and R8-DONE, then closed with /exit; the session is gone.

### Round 18 (goal: close Δ = 6 at t = 4)
- **18.0 (23:13 PT): launched.** Peer session neon27 is working on R9, stability for δ = 5..14 (brief in notes/neon27/BRIEF_E934_27.md). In parallel I am re-verifying R8.4 (the 6-regular girth ≥ 8 case) myself. The disk gate is still in force: no Lean.
- **18.1 (23:18 PT): R8.4 independently re-verified (notes/REG8_18.md).**
  - My own enumeration also gives 2412 profiles, so the case set is complete.
  - My own Stage-2 argument (exact integer maximisation with Mantel and a balance condition I derived myself) leaves 0 survivors. It does not use agy's U_diff, which I could not re-derive.
  - Status: PROVED (computer-assisted). 6-regular H = G with girth ≥ 8 ⇒ |E| ≤ 1296.
- **18.2 (23:41 PT): checkpoint.** neon27 is still working on R9, with no output file yet. The general case 1297–1306 is still open. Next: verify R9 when it lands.
- **18.3 (00:13 PT): neon27 stopped.** At 00:13 PT the agy CLI reported "Individual quota reached" (resets about 01:23 PT). The work dir was empty: no R9 output and no claims to verify. I closed the session cleanly with /exit. Its last progress line said the 6-regular all-girth case at δ = 9 kills 7 of 8 target cases; that is an unverified fragment and is not recorded as a result. I am continuing the stability work myself.
- **18.4 (00:30 PT): 6-regular H = G with girth 7 (REG8_18 §Extension).**
  - |E| = 1305 is ruled out: PROVED (computer-assisted, my own derivation).
  - |E| = 1302 and 1299 remain open: 2 and 88 profiles survive, all with lateral edges, and the bottleneck is the crude lateral correction.
  - Combined with R8.3 (≤ 1306) and the girth-8 result: a 6-regular H = G of girth ≥ 7 has |E| ∈ {1296 or less, 1299, 1302}.
- **18.5 (00:31 PT): round 18 status. Δ = 6 at t = 4 is NOT closed.**
  - **Done:**
    - (1) The girth ≥ 8 regular case is fully verified: exhaustive (2412 profiles) and independently re-derived.
    - (2, partial) The 6-regular girth-7 case at |E| = 1305 is excluded.
  - **Open:** girth-7 regular at 1302 and 1299; girth ≤ 6 regular; and all non-regular cases or H ⊊ G for 1297–1306. Stability reduction (2) is therefore not achieved.
  - **What a fix needs:** replace the global constants M_P and M_Q in the lateral cross term with root-local bounds. The row sums R_i(v) = Σ_{x ∋ i}(k(x) − 1) − 250 are local to v, which may help. Also use the exact lateral-forest structure: the lateral graph is a forest when e ≤ 6, by girth 7.
  - **Lean plan (3):** not started, since the case is not closed; it stays queued behind the disk gate.
  - The PR body is updated.

### Round 19
- **19.0 (00:34 PT): 6-regular H = G with girth ≥ 7 ⇒ |E| ≤ 1296. PROVED (computer-assisted, my own work; REG8_18 §Round 19).**
  - The new ingredient is a per-vertex Minkowski split D = M + ε, where both terms are local to the root. It removes the global M_P and M_Q constants and the λ-inflation.
  - With it, 1302 and 1299 are closed.
  - Next: regular graphs of girth ≤ 6.
- **19.1 (00:37 PT):** wrote a self-contained summary with a Lean plan, notes/DELTA6_REGULAR_19.md. The Lean plan is queued behind the disk gate. Prepared brief E934-28 (girth ≤ 6 regular, then stability) for agy once its quota resets.
- **19.2 (01:00 PT):** opened neon28. It is still over quota (resets about 01:18 PT); I will resend the prompt once it resets. No purchase was made.
- **19.3 (01:22 PT): girth-6 row identity verified (rowid6.py, my own; 750/750 exact checks).** The check ran on an 8-lift of the PG(2,5) incidence graph, which has girth 6 and a C₆ through every sampled root. The identity is
  a_v(i, j) = Σ_{z ∈ ch(br_j) ∩ N₄(u_i)} [w₄^{(u_i)}(z) − Σ_{y par z} w₃^{(u_i)}(y) − λ′_i(z)] + Σ_{z ∈ ch(br_j) ∩ N₃(u_i)} c_i(z).
  Its main-term row sum is Σ_z f_z(v)(w₄ − f_z(v) − 2) in the u_i frame. The girth-6 extension can be built on this.
- **19.4 (01:37 PT): checkpoint.** neon28 has been running R10 (girth-6 regular) since 01:24 PT and is still deriving the profile equations; no output yet.
- **19.5 (02:03 PT): checkpoint.** neon28 is building the R10 exhaustive verifier (explore_r10.py, stage1_r10.py). There are no claims yet.
- **19.6 (02:21 PT): checkpoint.** neon28 is still iterating on the R10 verifier (now at stage2b). No claims yet.
- **19.7 (02:41 PT): checkpoint.** neon28 is iterating stage2c/2d on k = 4, which suggests k = 4 is the bottleneck. I asked it for an interim R10.md.
- **19.8 (02:50 PT): checkpoint.** neon28's status line claims girth-6 k = 2 and 3 are eliminated. This is UNVERIFIED, and there is no R10.md yet. k = 4 is still in progress (stage2e).
- **19.9 (03:03 PT): imported neon28 R10 (notes/neon28/R10.md, scripts/lat2t/r19/verify_r10.py). UNVERIFIED.** It claims girth-6 regular is closed at k = 2 and k = 3 (|E| = 1305, 1302), and that k = 4 (1299) is open with 276 survivors, all with non-0-1 f.
- **19.10 (03:05 PT): R10 review (partial) and close-out.**
  - **Rerun:** verify_r10.py reproduces its results (log in r19/verify_r10.log):
    - k = 2: 0 of 1090 survive; worst margin −771.
    - k = 3: 0 of 15225 survive; worst margin −6.35, which is thin.
    - k = 4: 276 survive, all with X_ov > 0.
  - **Re-derived by hand:** the L₃^{(γ)} formula (7 − 4γ, 15 − 6γ, the λ₂ coefficient); c_γ = w/2 + γ(w − m) − y_k(6 − m); the identity Δ_wm = 4c_{p2} + 6c_{p3} − λ₂ − 2λ₃; and the symmetry of w₄ used in the Moon–Moser charge. The row identity it uses is consistent with my rowid6.py.
  - **Not verified independently:** the global C₆ charges (K₆ and N_{≥4}), the KST and balance contrasts of Stage 2, and the completeness of the 276k-profile enumeration.
  - **Status:** girth-6 regular at |E| ∈ {1305, 1302} is excluded **by agy, script-reproduced, partly hand-checked, not independently verified.** 1299 is open.
  - neon28 was closed cleanly with /exit; R11 was not reached.
- **20.0 (03:07 PT): round 20, first checkpoint (R10 audit).**
  - **New script:** r20/charges_check.py (my own code) tests the generic-girth-6 lemmas of R10 on two random 6-lifts of the PG(2,5) incidence graph (n = 372). All of the following pass, with 0 violations:
    - R10.3.1: f_x(i) ≤ p₃^{(u_i)}(x).
    - R10.3.2: E_i(v) ≤ C₃(u_i).
    - R10.4.2, pointwise: f = r ⇒ p₃^{(u)}(x) = r.
    - R10.4.2, global: ΣX₂ ≤ 4Σc_{p2} holds with equality in both graphs; ΣX₃ ≤ 3Σc_{p3} also holds.
    - The indicator inequality used for K₆.
  - **K₆ hand-check:** I re-derived compute_K6 by hand. The bound is |M_C| ≤ |N₄(x₁)| − (W(x₂) + W(x₆)) + a + E-terms, with W = 125 − losses. That gives 250 − k + C₃ − 250 + 50 + P_max + ε⁺ + 2C_max + loss, which matches the code's 50 − k + P_max + 2C_max + (C₃ + loss₂₆ + ε⁺). The loss₂₆ term (2c_{p2} + 4c_{p3} + 2e + λ₂) and the ε⁺ term (2e + 2c_{p2} + c_{p3} + (e + c_{p2} + c_{p3})·min(X_ov, C_max)) agree with my own term-by-term bounds. **Status: hand-checked, consistent.**
- **20.1 (03:09 PT): R10 audit, continued.**
  - **Completeness of R10's profile list (hand audit of enumerate_profiles):** consistent. I checked the following against my own derivations:
    - Class equations: |N₃| = 150 − C₃, |N₄| = 250 − k + C₃, Σm = 750 − 6C₃ − 2e, and the r12 equation.
    - The F2 edge classes: only edges with k + k′ ≥ 6, which is forced by the clique condition; all 14 costs y_k + y_k′ − 1 checked.
    - N_{≥5} = ∅.
    - The w − m patterns for c_{p2} ∈ {1, 2} and c_{p3} = 1.
    - Type ranges.
    I did not re-enumerate with my own code, so the counts 1090 / 15225 / 276472 are not independently reproduced.
  - **The thin 1302 margin (r20/thin3.py):** the closest kill (−6.35) is a profile with c_{p2} = c_{p3} = e = 0, X_ov = 1, n₂₂₂ = 7 and types (3,4,4)×1, (4,4,4)×15. Without the α₂·X_ov credit of 20 it would **survive** Stage 1 (+13.65). So k = 3 depends on the X₂ charge. That charge is checked empirically (20.0, tight) and by hand, but it is not a formal proof.
  - **Stage 2 is not verified.** The 8 Stage-1 survivors at k = 3 are all "girth-8-like" locally (c_{p2} = c_{p3} = e = 0, X_ov ≤ 2) and are killed only by Stage 2 infeasibility. My r18 Mantel argument does **not** transfer, because H[V₂, V₄] may contain 6-cycles at girth 6. Also unverified: the 24·#C₆(H[B*]) loss in LB, which is absorbed by K₆.
  - **Status:** girth-6 at k = 2 and 3 remains "agy, partly audited". The remaining dependencies are the Stage 2 balance and the C₆-in-B* LB loss.
  - **1299 not attempted;** the (2,4,4)/(2,3,3) tightening was out of time.
  - **R11 started (notes/R11_START_20.md):** Lemma 20.1 (local regularity at full roots) is proved, but there is no reduction yet.
- **20.2 (03:11 PT): independent check of R10's Stage 2 at k = 3 (1302), done.**
  - **Profiles checked:** the 8 Stage-1 survivors (r20/s2probe.py). All have c_{p2} = c_{p3} = e = 0, so B₃(v) is a tree.
  - **Method (r20/g6_k3_stage2.py, g6_k3_stage2b.py, my own code):** my r18 per-branch balance (125 edges per branch, F2 complementarity, spread of n₃(i) ≤ ⌊T/3⌋), plus the no-C₄ bound b_Q ≥ max(⌈e_Q/2⌉, e_Q − C(a_Q, 2)) in place of Mantel, which is invalid at girth 6. Each non-0-1 vertex is charged as extra spread: 2 for (3,4,4), 1 for (2,3,3).
  - **Result:** all 8 are **INFEASIBLE.** Sanity: balanced placements (n₂ = 3, 6) are found feasible.
  - **Consequence:** for k = 3, R10's Stage 2 is now independently confirmed, and these 8 profiles cannot occur at all, whatever the bracket says.
  - **Still unverified at k = 2 and 3:** R10's Stage-1 bracket for profiles with c₆ > 0 or X_ov > 0. That bracket uses N_ε, the P/Q type bounds, the K₆ supply and the X₂ credit; all of these are hand- or empirically checked, but I have not re-implemented them.
- **20.3 (03:14 PT): 1299 attempt and close-out.**
  - **Feasibility test:** r20/g6_balance.py (my own) is an exact, fast balance + no-C₄ feasibility test. It uses the degree sequence of a loopless multigraph on the s_Q slack. It reproduces 20.2 (all 8 k = 3 profiles infeasible, and the sanity cases feasible).
  - **Applied to 1299:** I ran it on neon28's k = 4 survivors with c_p = e = 0 (r20/g6_k4_filter.py; regenerate the survivor list with surv4.py). **All 67 are feasible.** These survivors die only through an E_bad-norm argument, not through balance.
  - The other 209 survivors (c_{p2} ≥ 1 or e ≥ 1) need a modified branch count (125 − losses) and were not tested.
  - **1299 at girth 6 is still OPEN.** The next step is to bring the exact E_bad maximization over balance-feasible placements (as in r18 reg8_exact) to girth 6. It needs the no-C₄ bound instead of Mantel and the C₆ charge (β), and the (2,4,4)/(2,3,3) vertices handled as exact E_Q multiples, not by the triangle inequality.
- **21.0 (03:24 PT): girth-6 profile lists re-enumerated with my own code.**
  - **Method:** r21/g6_enum.py, written from my own derivation with a different loop structure. It uses types (k, m, w, mode), the exact mode counts, and an edge solver over all pairs a + b ≥ 6 with the zero-cost pairs forced.
  - **Result at k = 2 and 3:** **1090 and 15225 profiles.** Compared as sets of canonical keys (r21/cmp_agy.py), they are identical to neon28's lists (0 differences either way).
  - k = 4 is running.
- **21.1 (03:25 PT): girth-6 Stage 1 rewritten by me (r21/g6_stage1.py, derivation in notes/G6_ROUND21.md).**
  - **Result:** it reproduces R10 exactly. k = 2: K₆ = 60, 0 survivors, worst −771.00. k = 3: K₆ = 74, the same 8 survivors, worst kill −6.35.
  - **With 20.2** (those 8 are infeasible, my own code): **6-regular H = G of girth 6 with |E| ∈ {1305, 1302} is excluded, independently verified.**
  - **6-regular status:** |E| ≤ 1299 for every girth. 1299 is open only at girth 6.
- **21.2 (03:32 PT): k = 4 profile list confirmed, and my own Stage 2 is written.**
  - **k = 4 list:** 276472 profiles, identical as a set to neon28's (r21/cmp_agy.py).
  - **Stage 2 (r21/g6_stage2.py):** a relaxed but exact upper bound on ‖E_bad‖² over balance-feasible placements, valid for any c_{p2}, c_{p3}, e:
    - It uses the modified branch counts 125 − loss_i.
    - Every k = 2 vertex is counted exactly as f_a f_b · E_Q; this is the (2,4,4)/(2,3,3) tightening.
    - Σc² is maximized exactly by DP, and ΣR² is minimized exactly by water-filling.
  - **Regression at k = 3:** 7 of the 8 Stage-1 survivors are infeasible and 1 is killed (−344.9); consistent with 20.2.
  - The k = 4 run (α₂ = 40, α₃ = 240, no Moon–Moser β charge) is in progress.
- **21.3 (03:44 PT): k = 4 (1299), run in progress.**
  - **My own Stage 1 at k = 4:** K₆ = 87, which matches. 4066 profiles survive. I use no Moon–Moser β charge, which I have not verified. Worst kill −0.18.
  - **By N₃ type** (c_{p2}, c_{p3}, e): (0,0,0) 2463, (1,0,0) 1191, (0,0,1) 331, and 81 others.
  - **Stage 2** (r21/g6_stage2.py) is running in parallel (r21/s2par.py, 120 s cap per profile). Early samples: a good fraction is infeasible, but some survive with margins of +50 to +230. Decoupling max Σc² from min ΣR² is loose for concentrated placements.
- **21.4 (03:52 PT): 1299 not closed by my Stage 2. Round 21 close-out.**
  - **Sample result:** on a random sample of my 4066 Stage-1 survivors (20 s cap per profile; stopped at "300 {'surv': 185, 'infeas': 49, 'timeout': 54, 'killed': 13}"), my decoupled Stage 2 leaves roughly 60% surviving, often with margins in the hundreds. It is much weaker than R10's Stage 2, which reaches 276 using the Moon–Moser β charge and the 2-vs-4 contrasts; I have not verified either of those.
  - **Next:** couple Σc² and ΣR², for example by branch-and-bound over B vectors with the decoupled bound as the cut, and verify the Moon–Moser τ charge (R10.4.3) before using β.
  - **R11 not advanced.**
  - **Decisive this round:** 6-regular girth-6 at 1305 and 1302 is independently verified (21.0 and 21.1 with 20.2), and the k = 4 profile list is confirmed (21.2).
- **22.0 (03:56 PT): the two global charges (notes/CHARGES_22.md).**
  - **X₂/X₃ charging: PROVED** (Lemma 22.1, needs only girth ≥ 5). So 1305 and 1302 at girth 6 no longer rest on any empirical step.
  - **Moon–Moser β charge: GAP.** The constant N_{≥4}/6 needs to be 2N_{≥4}/6, because the k = 4 side of a cycle depends on v. With the corrected constant, R10 at β = 45 leaves 1150 survivors at 1299, not 276. Rescanning β ∈ {0, 15, 30} is running.
- **22.1 (03:58 PT): rescanning β with the corrected constant (neon28's verifier, r22/beta2_b*.log).**
  - k = 4 survivors: β = 0 → 547, β = 15 → **399**, β = 30 → 558. The earlier 276 used the unproven N/6 constant.
  - At β = 0 its Stage-1 survivor count is 4066, exactly matching my own Stage 1. Its Stage 2 then kills 3519 of the 4066, mostly as infeasible, using the 2-vs-4 and 1-vs-5 contrasts with sign cancellation. I have not verified those contrasts.
  - **Coupled B&B Stage 2 (r22/g6_stage2c.py, my own):** it branch-and-bounds over the per-branch degree vector B and places each non-0-1 V₂ vertex's f-excess exactly. On a 12-profile diagnostic it kills only 4.
  - **The bottleneck is not the Σc²/ΣR² decoupling.** It is the window width Dtot: crude spread allowances for the V₄ excess and for the bad k = 3 vertices (up to 16), which make balance nearly vacuous for concentrated placements. Full run in progress.
- **22.2 (04:00 PT): exact contrast constraints added to my Stage 2 (r22/contrasts.py, my own derivation).**
  - **What they are:** 15 two-vs-four and 6 one-vs-five contrasts on the vector B − A − ex₂, derived from the branch identity.
  - **Key step:** the per-vertex form Σ_i w_i·n3good(i) = (1/3) Σ_{good x} w(S(x))(T_x − ρ_x). A good–bad k = 3 edge then cancels against the bad vertex's own f-contribution, which gives a range of [−3 − ex, 3 + 2ex] per bad (3, ·, ·) vertex for 2-vs-4.
  - **Effect on the 12-profile diagnostic:** one more profile killed. It is still far from R10's Stage 2.
  - **Coupling bad-k3 edges against E₃₄ fails:** I tried charging each bad k = 3 vertex's non-good edges against the E₃₄ budget. It is not valid, because bad–bad (complementary-triple) edges consume neither budget. I reverted it.
  - The full rerun on all 4066 survivors is in progress.
- **22.3 (04:04 PT): exact-degree search and the corrected β charge added to my Stage 2.**
  - **Exact-degree search (r22/exactdeg.py):** at each leaf, a DFS over multigraphs b with the exact degree vector B. This removes the last decoupling. It changed nothing on the diagnostic: the survivors are genuinely near-extremal in my relaxed model (all V₂ on one pair, so c_Q ≈ 17 against θ² ≈ 350).
  - **Moon–Moser charge:** −βτ(b) per pair from the triangle bound on the contracted graph, with m_Q ≥ e_Q − b_Q − Δ₄⁺. The supply uses the **corrected** constant β·(2N_{≥4}/6)·c₆ (r22/stage1_beta.py, N_{≥4} = 16, matching).
  - **Samples of 120:** β = 15 → 58 survive, 56 killed, 6 time out (Stage-1 survivors 5000+). β = 45 → 68 survive (13139 Stage-1). β = 120 → 93 survive (75630 Stage-1).
  - Full β = 15 run in progress.
- **22.4 (04:12 PT): full β = 15 run is at "1500 {'surv': 640, 'killed': 773, 'timeout': 88}"** (≈ 42% surviving so far). It will leave on the order of 2000+ survivors, far more than neon28's 399 with the same corrected constant. Most of the gap is neon28's unverified Stage-2 balance machinery (strong 6-vertex balance and the U_diff pair bound).
- **22.5 (04:31 PT): round 22 close-out.**
  - **Full β = 15 run of my Stage 2, on 5441 Stage-1 survivors:** 2740 killed, **2375 survive**, 326 time out (counted as surviving). **1299 at girth 6 is still OPEN.** The best count, from neon28's machinery with the corrected constant, is 399, but that machinery's balance part is unverified.
  - **Decisive this round:**
    - X₂/X₃ charging is proved, so 1305 and 1302 at girth 6 are now fully proved (computer-assisted, with no empirical step).
    - The Moon–Moser β charge in R10 had a factor-2 error. The corrected constant 2N_{≥4}/6 is proved.
  - **R11 not attempted.**
  - **Next:** re-derive neon28's strong 6-vertex balance and U_diff pair bound (R10 §4.2–4.3) and add them to my Stage 2. The remaining slack is in the window width Dtot, not in the E_bad maximization.
- **23.1 (04:48 PT): branch balance re-derived from scratch (notes/BALANCE_23.md, r23/balance23.py, r23/g6_stage2d.py).**
  - **Pooled excess cap E_i ≤ Cmax: PROVED** from Lemma 22.1. This is exactly what neon28's `3·min(Xov,2Cmax) − Xov` term needs.
  - **Wider allowances removed:** the additive X24/oth/bad-k3 spread allowances in Dtot are replaced by an M-pinned, exact interval-sum leaf test plus a prefix prune. Bad k = 3 vertices now have exact per-vertex contrast terms.
  - **Pair bound:** a two-sided KST cherry bound. It is identical to neon28's `L_kst`, which I re-proved.
  - **Regression:** all 8 k = 3 survivors are still killed.
  - **β = 15 rerun on all 5441 Stage-1 survivors (14 workers, 60 s cap):** at 1700 profiles the result is 581 surv / 1067 killed / 53 timeout, a 34% survival rate against 44% for r22.
- **23.2 (04:48 PT): neon28's U_diff checked.**
  - Pair contrast: 6d_Q + 3Σ_{R meets Q} d_R ≤ Φ⁺ + 2(n4 − n2), with d_R = b_R − a_R.
  - Lower bound on the other pairs: d_R ≥ −v_R/2 (KST lemma, a finite check for a ≤ 13 with n2 ≤ 13 asserted), and d_R = b_R ≥ 0 for unoccupied pairs.
  - Together these give d_Q ≤ ⌊(4(n4 − n2) + 2Φ⁺ + 3V)/12⌋ = U_diff. **Sound.**
  - Φ⁺/Ψ⁺ are bounded by my per-term greedy maxima, the capped-Σc² Gram path (c_Q ≤ 2a + U_diff, R_i ≥ 2A_i + z_min, water-filling) is sound, and check_balance_strong is sound.
  - **No gap found in §4.2–4.3 so far.** A per-profile comparison of neon28 versus mine is running to locate where my relaxation is weaker.
- **23.3 (04:59 PT): stage2d full β = 15 result:** 3406 killed, **1847 survive**, 188 time out, out of 5441. Round 22 had 2375 survivors. The gain comes from the pooled E_i ≤ Cmax, the M-pinned leaf test, and the exact bad-k3 contrasts.
- **23.4 (05:00 PT): per-profile comparison with neon28 (r23/agy_perprof.py → /var/tmp/e934/r23_agy15.pkl, reproducing 4407 infeas / 635 killed / 399 surv).**
  - I took profiles that neon28 calls infeasible and I keep, then tested my witness z = B − A against neon28's own z-contrast and check_balance_strong (r23/gapdiag*.py). **It passes them.**
  - The difference is the V₂→V₄ edge lower bound. I used e_Q ≥ q_min·a_Q − (e25 + e26) **per pair**. neon28 uses a **joint** budget, e_Q ≥ 4a_Q − v_Q with Σ_Q v_Q ≤ V_tot = e25 + e26 + Σ_{V₂}(4 − q_x), and Pareto-minimal L tuples.
  - **The joint budget is sound.** Each x ∈ V₂(Q) has q_x = 6 − m_x ≤ 4 edges into N₄, and at girth 6 these go only to V₄(Q) (the complement pair) or to k ∈ {5, 6} vertices.
  - Examples my per-pair bound got wrong:
    - A (2,6,6) vertex made q_min = 0, so L ≡ 0.
    - With a = (5, 1, 1) and V_tot = 2, mine gave L = (9, 2, 2), but jointly L ∈ {(10,3,3), (10,4,2), (10,2,4), (9,4,4)}.
  - Implemented in r23/g6_stage2e.py (Ltuples). The τ charge stays per-pair with e_Q ≥ 4a_Q − V_tot, which is conservative. The k = 3 regression still kills all 8. The full β = 15 run is in progress.
- **23.5 (05:11 PT): stage2e (joint budget) at β = 15, in progress:** 1100 of 5441 profiles done, 984 killed / 73 surv / 44 timeout (6.6% surviving, against 34% for stage2d). It projects to about 360 survivors plus about 200 timeouts, comparable to neon28's 399.
  - Output goes to r23/s2e15.log and /var/tmp/e934/r23_s2e15.pkl, with an ETA of about 05:55 PT.
  - **No gap in R10 §4.2–4.3:** strong balance, U_diff, KST L_pair and the joint V budget are all re-derived and sound (BALANCE_23.md §5). **1299 at girth 6 is still OPEN.**
- **24.0 (05:20 PT): round 24.** stage2e at 2000 of 5441: 1780 killed / 138 surv / 83 timeout.
  - **New: r23/g6_stage2f.py.** The Moon–Moser τ charge now uses the joint budget, via `joint_tau`. A DP over occupied pairs finds min Σ_Q τ_Q(4a_Q − v_Q) subject to Σ v_Q ≤ V_tot and b_Q ≥ kst_L(a_Q, 4a_Q − v_Q).
    - **Valid:** τ is nondecreasing in e_Q, since m(4m − a²)/(3a) is clipped at 0, and the true split is one of those minimized over.
    - **Leaf infeasibility:** if no split is consistent with b, the leaf is infeasible.
    - **Regression:** the k = 3 survivors are all still killed.
  - Driver: r23/s2f_par.py, which reruns the stage2e survivors and timeouts with a raised cap. Classifier: r23/classify24.py.
- **24.1 (05:35 PT): residual classification (preview, on neon28's 399 β = 15 survivors, a proxy until stage2f is final).**
  - **By (cp2, cp3, e, λ2):** (0,0,0,0) 228, (1,0,0,0) 136, (0,0,1,0) 23, (2,0,0,0) 9, other 3.
  - **Xov:** mostly 3–6.
  - **Dominant types:** (4,4,4), (3,4,4) (bad k = 3), (2,4,4), (2,3,3), (4,3,4), (3,2,3).
  - **Top survivor:** cp = 0, six (3,4,4), twelve (4,4,4), n222 = 6, e24 = 24.
    - Its θ budget: √LB0 = 53.28, √lhs = 30.20, and the six bad-k3 vectors cost 6√6 = 14.70 by the triangle inequality.
    - **The joint Gram does not save it.** With 17·e_Q plus six aligned (2,1,1) vectors, F = 346.8 + 2·6·25.5 + 216 = 868.8 (norm 29.5), above the 23.08² needed. So the triangle inequality is nearly tight there.
  - **Conclusion:** the residual is not a Stage-2 relaxation artifact. Closing it needs information beyond a single root.
- **24.2 (05:35 PT): NEW exact tool, type duality (r23/duality24.py). PROVED.**
  - **Lemma 24.1:** for d(v,x) = 4 in a girth-6 graph, k_v(x) = m_x(v), m_v(x) = k_x(v), w_v(x) = w_x(v).
    - k counts the neighbours of v at distance 3 from x, and m counts the neighbours of x at distance 3 from v.
    - Every 4-path v..x is a geodesic, and by girth ≥ 6 a branch's 3-path to a given N₃ vertex is unique, so w is the 4-path count, which is symmetric.
  - **Consequence:** Σ_v n_(k,m,w)(v) = Σ_v n_(m,k,w)(v). If (m,k,w) occurs in no profile, then no root has a (k,m,w) vertex.
  - **Fixpoint on all 276472 k = 4 profiles:** 12 types are forbidden, namely (2,1,3), (2,4,5), (2,5,5), (2,5,6), (2,6,6), (3,5,6), (3,6,6), (3,6,7), (4,5,6), (4,6,6), (4,6,7), (5,6,7). This leaves 186962 profiles.
  - Effect on neon28's 399: 12 removed, 387 left.
  - **LP form (r23/duallp24.py, killed-profile margins taken as 0, which is valid but weak): FEASIBLE.** A single surviving profile is already self-balanced.
  - **Next exact tool:** a margin-weighted duality LP, with Σ_p π_p M_p ≥ 0, true negative margin certificates for the killed profiles (rerun stage2 with lhs + s), and more symmetric invariants (N₄–N₄ edge classes, c6, X_r totals).
- **24.3 (05:42 PT): self-balanced survivors.** Only 4 of neon28's 387 duality-alive survivors are self-balanced, and these are what keep the weak LP feasible:
  - (4,4,4)×18 with n222 = 6;
  - (4,4,4)×19 with n222 = 7;
  - two cp2 = 1 profiles built from (3,3,4,1)/(4,3,4,1) types.
  - The other 383 need killed profiles to balance them. So the margin-weighted LP, with real negative margins, is a genuine test for those 383.
  - stage2e is at 4000/5441: 3568 killed / 276 surv / 157 timeout.
- **24.4 (06:04 PT): resumed after the host restart.** The stage2e run had completed before the restart, at 05:57 PT.
  - **FINAL stage2e β = 15:** 4853 killed / **366 surv** / 222 timeout out of 5441 (r23/s2e15.log, /var/tmp/e934/r23_s2e15.pkl).
  - The chain (r23/chain24.sh) survived and started stage2f automatically on the 588 survivors and timeouts (300 s cap, node cap 2e6).
  - The PR #310 body has been pushed with the final count.
- **24.5 (06:04 PT): cross-tabulation, mine × neon28 × duality (r23/s2e_dual.py).**
  - **Mine survive and neon28 survive:** 364, of which 352 are duality-alive.
  - **Disagreements:**
    - Mine kill, neon28 survive: 35.
    - Mine survive, neon28 infeasible: 2.
    - Mine time out: 222, all of which neon28 kills or finds infeasible.
  - **Duality-alive:**
    - Mine alone: 508 (352 + 2 surv + 154 timeouts).
    - Intersection of every sound verdict (mine ∩ neon28 ∩ duality): **352**.
  - **Self-balanced core:** the 4 self-balanced profiles from 24.3 survive in both mine and neon28.
    - (4,4,4)×18 with n222 = 6, margin 123.7.
    - (4,4,4)×19 with n222 = 7, margin 40.5.
    - Two cp2 = 1 profiles, with margins 5.9 and 47.9.
    - **No type-count LP can remove these.** Any duality or averaging argument still leaves them.
- **24.6 (06:04 PT): stage2f early.** At 26 of 588, the joint-budget τ has changed no verdict (18 surv→surv, 8 timeout→timeout). (Correction: V_tot > 0 for 393 of the 508 alive profiles, so the small leverage is not because V_tot = 0. More likely the τ bound itself is near 0 at the survivors' m_Q.)
- **24.7 (06:05 PT): classification of the 508 duality-alive stage2e survivors and timeouts.**
  - **(cp2, cp3, e):** (0,0,0) 348, (1,0,0) 116, (0,0,1) 30, (2,0,0) 11, other 3.
  - **V_tot:** 0 for 115, 1–4 for 308, 5–8 for 85.
  - **|N₅| = 0 for all 508.** Every surviving root has eccentricity 4, so any counterexample at 1299 would have **diameter 4** (n = 433).
  - **Since girth is 6:** some root lies on a 6-cycle and has cp2 + cp3 ≥ 1. So π puts mass ≥ 6/433 on the 130 profiles with cp2 ≥ 1.
- **24.8 (06:05 PT): next exact tool, a distance-matrix spectral test for diameter 4.**
  - **Why:** all survivors have N₅ = 0, so A₄ = J − I − A − A₂ − A₃ exactly, with A₂ = A² − 6I (girth ≥ 5). A₃ = A·A₂ − 5A − C, where C is the 0/1/2 coincidence matrix of the p2/p3 vertices, and these are exactly the profile's cp data.
  - **Test:** A₄ ≥ 0 entrywise, its row sums equal |N₄| at every root (π-averaged), and for each eigenvalue θ ≠ 6 of A the eigenvalue of A₄ is ≥ −(max row sum).
  - **Combined with:** the duality-balanced π, a Delsarte/moment LP in the spectral measure (tr A^r for r ≤ 7 from the profile data: tree counts + 12·#C6 + lateral 7-cycles), and the mass ≥ 6/433 on cp ≥ 1 roots.
  - **Target:** the self-balanced core and the margin-weighted mixtures that duality alone cannot kill.
  - **R11 not advanced.**
- **24.9 (06:25 PT): stage2f partial (300 s cap):** `125 {('surv', 'surv'): 82, ('timeout', 'timeout'): 28, ('timeout', 'killed'): 15, ('surv', 'killed'): 1}`, as (stage2e verdict, stage2f verdict) pairs.
  - One stage2e survivor is now killed (which must come from the joint τ, since survivors are not cap-limited), and 15 of 43 former timeouts are now killed.
  - At this rate the full 588 takes about 3 h. It keeps running under r23/chain24.sh, and r23/classify24.py runs afterwards.
  - **1299 at girth 6: OPEN.** The current residual is the 352 profiles that every sound verdict keeps, all of diameter 4, plus the 4-profile self-balanced core.
- **25.1 (06:30 PT): Lemma 24.1 stress-tested on 12 graphs (r25/lemma24_test.log).** 113,898 distance-4 pairs, **0 failures**, symmetric aggregate type counts. The lemma is purely metric; girth >= 6 is used only for w = Σ f.
- **25.2 (06:33 PT): diameter-4 spectral moment test built (notes/SPEC_25.md, r25/spec25*.py). Proved constraints are S1–S4 there.**
  - Degree 8 is feasible for all 508 profiles, so no mixture can be killed (convexity).
  - Degree 10 for the core (4,4,4)×18 profile: the m10 window is [295889, 296623] against the profile's lower bound 295344. **Not killed.** It only forces a variance budget of about 545–1279 on the N3/N4 incidence sums.
  - **Verdict:** the spectral method is too weak at n = 433. The next tool is an exact ILP at a core root on the N3–N4–N4 incidence structure, with the variance budget from S4.
  - stage2f is at 150/588: 97 surv→surv, 1 surv→killed, 22 timeout→killed, 31 timeout→timeout.
  - **R11 not attempted.**
- **26.1 (06:44 PT): HARD-CORE PROFILES P1 AND P2 KILLED (r26/core_exact.py, core_lp.py, core_farkas.py).**
  - P1 is (4,4,4)×18 with n222 = 6; P2 is (4,4,4)×19 with n222 = 7.
  - **Exact count-level integer program at a root.** Variables: n_T (20 triple supports), b_Q (V4 supports Q^c), and the edge-class counts g (T–T^c), h (T–V4_Q with Q ⊂ T), c (V2_Q–V4_Q).
  - **Constraints, all proved at the root:**
    - **(C1) coverage:** #{x ∈ N4 : i ∈ S(x)} = 125 for every branch. Here cp = e = 0 and w = k, so each N3 vertex has exactly 5 N4-children and f ≤ 1.
    - **(C2) clique rule:** an N4 edge needs S ∪ S' = [6]. Hence V2_Q is adjacent only to V4 with support Q^c; V4 is adjacent to V2_Q, to T ⊇ Q, or to V4 (E44 = 0 here); T is adjacent to T^c or to V4_Q with Q ⊂ T. Degrees are 4 / 2 / 3, and N5 = ∅.
    - **(C3)** the class totals E33, E34 and E24.
    - **(C4) KST:** b_Q ≥ L(a_Q), with L = 0, 4, 7, 9, 10, 10, 12, 14. This holds because V2(Q)–V4(Q) is C4-free with V4 degree ≤ 2: 2d2 + d1 = 4a and d2 ≤ C(a,2).
  - **Every V2 placement was enumerated** with Σ L(a_Q) ≤ n4: 1905 for P1 and 2010 for P2.
  - The LP relaxation is infeasible in every case, and **each has an exact rational Farkas certificate** (all 3915 verified in Fractions).
  - **Why Stage 2 missed it:** Stage 2 used a balance window D3 = ⌊(T+R)/3⌋ = 4. The exact per-class degree equations 3n_T − h_T = 3n_{T^c} − h_{T^c}, combined with coverage, are much stronger.
  - **Remaining:** the hard core is now P3 and P4 (cp2 = 1). The same exact program, generalised, is the next tool for the whole 508-profile residual.
- **26.2 (06:51 PT): generalised exact count program (r26/gen_exact.py), a sound relaxation for any |N5| = 0 profile.**
  - **Classes:** (type, support, f-vector).
  - **Constraints:** the branch identity with loss_i ∈ [0, C3 + e]; class-pair edges only between covering supports; class degrees 6 − m; the E(k,k') totals; and KST in the relaxed form e(V2_Q, V4_Q) ≤ b_Q + C(a_Q, 2).
  - **Placements:** V2 placements are enumerated up to S6, which is valid because the profile data is label-free.
  - **Check:** it re-kills P1 (132 canonical placements) and P2 (313), both LP-infeasible.
  - **Not killed:** P3 and P4 (cp2 = 1, n222 = 1) are **feasible** in this relaxation. They need the finer cp2 structure: where the p2 vertex and its branches sit, the λ2 placement, and the mode-1 vertices adjacent to the p2 vertex.
  - **Running:** the full 508-profile run, in LP mode with 4 workers and a 900 s cap, writes to r26/gen_run.log and /var/tmp/e934/r26_gen.pkl.
- **26.3 (06:51 PT): agy** (one interactive tmux session `agy26`, in /workspace/e934_agy26) is still working on BRIEF_26.md: referee Lemma 24.1, and brainstorm on the hard core. Its answer will go to ANSWER_26.md.

### 26.4 (07:03 PST) agy referee and ideas; (7-LP) proved by me; first global LP
- **agy referee of Lemma 24.1** (notes/neon28/ANSWER_26_agy.md): the lemma is sound. The use step needs three things: (a) a complete per-root profile list with no averaging filters, (b) S(x) to include every branch of a multi-parent y, and (c) types aggregated to (k,m,w). Our duality code meets all three: it uses the complete 276,472 list and aggregates via t[:3].
- **(7-loc), checked by me:** Σ_{u∈N(v)} c7(u) ≥ 2c7(v) + R(v), with R(v) = Σ_{x∈N4}(6−m_x)(k_x−3).
  - First, c7(v) = Σ_{lateral yy'} p(y)p(y'). This is exact: a 7-cycle through v cannot shortcut, because a shortcut would close a cycle of length ≤ 5.
  - Each u_i also lies on the cycles u_i–z1–y1–a–b–y2–z2 for ab ∈ E(N4), with y1 ∈ N(a) ∩ branch i and y2 ∈ N(b) ∩ branch i. The z's are unique by C4-freeness and distinct by girth 6.
  - The clique rule gives S(a) ∪ S(b) = [6], so these cycles number ≥ |S(a)∩S(b)| ≥ k_a+k_b−6.
  - Every k=4 profile has |N5| = 0, so deg_{N4}(x) = 6−m_x. Summing over v gives the global inequality **(7-LP): 4Σ_v c7(v) ≥ Σ_v R(v)**.
  - Numerical check (test_7loc.py): 0 violations on n=120 cubic and n=150 max-degree-6 girth-6 graphs.
- **(★) Branch-Coverage lemma and (6-LP):** agy's claims, not yet verified.
- **lp7.py:** maximises Σπ(4c7_ub − R) over all 186,962 duality-alive profiles, subject to the duality balance.
  - The maximum is +24, reached by the pure (3,3,3) e=6 profile. So duality plus (7-LP) alone does not close the case.
  - Next step: add the per-profile stage-1/2 margin row Σπ·M ≥ 0. This needs the margins to be pickled first.
- **Running:** stage2f is at 300/588 (182 surv→surv, 63 to→to, 51 to→killed, 5 surv→killed). gen_run is at 10/508 (10 killed, 1 feasible).

## Round 27

### 27.1 (07:11 PST) Margins pickled; the global LP does not close yet
- **r27/margins27.py:** computes the exact stage-1 margins M1 for all 276,472 k=4 profiles, using run_beta(4,40,240,15): K6 = 87, N = 16. Result: 5441 are nonnegative, matching stage2e's 4853 + 366 + 222. Saved to /var/tmp/e934/r27_M1.pkl.
- **r27/lp27.py:** maximises Σπ·Mub subject to duality, (7-LP) and Σπ = 1.
  - Mub = M1 for stage-1 kills, stage-2 survivors and timeouts; Mub = 0 for stage2e kills. P1 and P2 are excluded.
  - **Max = +1028.6**, with or without (7-LP). The support is 3/4 on a stage2e-timeout profile ((2,4,4)×1, (4,4,4)×21, n222 = 10, M1 = 1371) and 1/4 on a cp3 = 1 profile ((4,2,4,3)×3) that stage2e kills, which supplies the dual (4,2,4) types.
  - So the summed-margin LP is not a closer while the timeouts and survivors carry their weak stage-1 margins. Closure has to come from per-root kills of the residual (gen_run, stage2f).
- **r27/gen27.py:** gen_exact plus cp2 anchor structure.
  - (A1) mode-1 support contains the parent pair A_a.
  - (A2) per-anchor counts.
  - (A3) no N4 edges between two neighbours of the same y_a.
  - (A4) each vertex has at most one neighbour in N(y_a) ∩ N4.
  - P3 and P4 are still **FEASIBLE** (r27/p34.log).
- **r27/loop27.py:** column generation. Solve the LP, kill the support profiles per root with gen27 (LP mode), and repeat. It is running.

### 27.2 (07:25 PST) agy's (★) and (6-LP) verified by me; P3 killed (IP); faster encoding
- **(★) Branch-Coverage lemma: VERIFIED** by me, line by line. Setting: e(v) = 0, N5 = ∅, x ∈ N4, y ∈ N(x) ∩ N3, i ∉ S(x).
  - d(u_i, x) ≥ 4, because d ≥ 3 and i ∉ S(x).
  - d(u_i, y) ≥ 4. Distance 2 would force i ∈ S(x). Distance 3 would need u_i–a–b–y with a ∈ N2, which makes by lateral, since N2 has no internal edges by girth.
  - So for each of the 5 vertices z ∈ N2^(i), the L(G)^4 condition on the edges u_i z and xy gives d(z,x) = 3 or d(z,y) = 3.
  - **Case d(z,x) = 3:** the path is z–w1–x'–x with w1 a child of z and x' ∈ N(x) ∩ N4. A middle vertex in N3 would give a lateral edge, and N2 has no N4 neighbours. The map (x', w1) → z is injective by C4-freeness.
  - **Case d(z,y) = 3:** the path is z–w1–w2–y. Here w1 = u_i is impossible, and N(z) ∩ N(y) = ∅. If w2 ∈ N2, then w1 has two parents, which is the β term. Otherwise w2 = x'' ∈ N(y) ∩ N4.
  - Conclusion: 5 ≤ β_i(y) + Σ_{x''∈N(y)∩N4} f_{x''}(i) + Σ_{x'∈N(x)∩N4} f_{x'}(i). ∎
- **Corollary: VERIFIED** (I checked all three cases, a4 = 0, a4 = 1 and a4 ∈ {2,3,4}).
  - It applies to a root with cp = e = 0, n111 = 0 and every non-free type equal to (4,4,4).
  - At such a root, any y adjacent to a (2,2,2) vertex has all five of its N4-neighbours of type (2,2,2). Hence 2·n222 = 5q, and the (2,2,2) vertices form a simple 5-regular graph on q vertices, so q ≥ 6.
  - So n222 is either 0 or at least 15 and divisible by 5. This gives a hand proof that **P1 (n222 = 6) and P2 (n222 = 7) are impossible at every root**, agreeing with the Farkas kill in 26.3.
  - Among the duality-alive profiles, 76 more are killed per root by this corollary; loop27 excludes them.
- **(6-LP): VERIFIED.**
  - c6(v) = Σ_y C(p(y),2) = cp2 + 3cp3. This is exact: a 6-cycle through v cannot shortcut, and two geodesics in different branches are internally disjoint.
  - Each x ∈ N4 and branch i give C(f_x(i),2) six-cycles u_i z1 y1 x y2 z2 that avoid v. Here z1 ≠ z2 by C4-freeness, and these cycles contain no other vertex of N1.
  - C(f,2) ≥ f − 1, so Σ_{u∈N(v)} c6(u) ≥ 2c6(v) + Σ_x (w − k). Summing over v gives **4Σc6 ≥ ΣXov**, with no need for N5 = ∅. It has been added to loop27.
- **P3 KILLED in IP mode** by gen27 with cp2 anchors: (3,3,4,1)×4, (4,4,4)×4, n222 = 1, n333 = 238.
  - Its LP relaxation is feasible, so the kill depends on integrality and there is **no Farkas certificate**.
  - Two independent encodings agree: V2 placements enumerated up to S6 (gen27.test) and V2 placements as binary variables (gen27.test_z). Both run on HiGHS.
  - **P4 remains FEASIBLE** even in IP mode: (3,3,4,1)×3, (3,4,4)×1, (4,3,4,1)×1, (4,4,4)×3.
- **test_z** (r27/tz2.py) matches enumeration on 12 of 12 profiles and is up to 1000× faster, since it needs one MILP per anchor configuration.
- **r27/zrun.py:** runs test_z in IP mode on the 508 residual profiles (3 workers, 240 s each). It is running.
- **loop27:** stopped. The LP takes about 3 min per iteration, so per-root sweeps make more progress.

### 27.3 (07:39 PST) zrun progress
- **zrun (test_z, IP mode, anchors):** 101 of 508 residual profiles done.
  - 92 killed per root, 6 feasible, 3 unknown (time cap).
  - The feasible ones are all cp = e = 0 with n111 = 0 and types (3,4,4)/(4,4,4) or (2,4,4)/(4,4,4), with n222 = 3 or 6. The corollary of (★) does not reach them: its case analysis assumes every non-free type is (4,4,4).
  - Next step: extend the (★) case analysis to m > k types, i.e. (3,4,4) with N4-degree 2.
- **stage2f:** 475 of 588 done.
- **gen_run (r26):** 50 done (40 killed, 9 feasible, 2 timeout).
- **PR #310 body:** updated with round 27.

## Round 28

### 28.1 (07:59 PST) (★) y-patterns for cp = e = 0; first attempt at B&B certificates
- **r28/gen28.py:** gen27 plus a (★) pattern layer for cp = e = 0 roots.
  - **Patterns:** a tidy y is one whose five N4-neighbours and their N4-neighbours are all clean (w = k). For a tidy y, (★) reduces to (P): c_i(y) ≥ m_x − 1 for every neighbour x and every i ∉ S(x). There are 4732 neighbour-support multisets obeying (P) per branch.
  - **Linking constraints:**
    - (Y1) every clean x has exactly one N3-neighbour per branch in S(x).
    - (Y2) each branch has 25 vertices in N3.
    - (Y3) the number of untidy y is at most Σ_noncl m·n + Σ_{noncl–c edges} m_c.
  - **Results on the 9 zrun survivors and unknowns (r28/t28.log):** 1 killed in IP mode, (3,4,4)×3, (3,5,5)×2, (4,4,4)×10, n222 = 5. Six are still feasible and 2 are unknown.
  - **Why it is weak:** (Y3) allows up to about 12 untidy y per non-clean vertex. The remaining step is exact slack accounting with f-vector patterns, but that pattern space is about 5M per branch at the class level.
- **r28/bb28.py:** depth-first B&B on HiGHS LPs, with an exact rational Farkas certificate checked at each pruned leaf.
  - The added variable bounds (2000) are implied by the equality rows.
  - On P3, the leaf certificates work, but the tree did not finish within 700 s. The kill stays IP-only (two encodings) for now.
- **zrun:** 201 of 508 done (155 killed, 33 feasible, 13 unknown). **stage2f:** 550 of 588. **gen_run:** 51 done.

### 28.2 (08:11 PST) Merged verdicts; LP rerun; status
- **stage2f FINAL** (588 total): 359 surv→surv, 141 timeout→timeout, 81 timeout→killed, 7 surv→killed. Among the 508 duality-alive profiles, 45 are newly killed by margin.
- **r28/merge28.py → r28/residual28.json:** one record per profile with its list of verdicts. Kill kinds:
  - FARKAS: per root, with exact certificates. P1 and P2 only.
  - HAND: the (★) corollary. None of the 508 needed it beyond P1 and P2.
  - LPKILL: r26 gen_run. Its pickle has not been written yet.
  - IP: zrun and zrunB, gen27.test_z on HiGHS. **Single encoding, no certificate.** The cross-check against enumeration (r27/tz2) agreed on 12 of 12.
  - MARGIN: stage2f. This comes from the summed inequality, so it is not a per-root kill.
- **Current merge:** 297 of 508 killed (250 IP, 45 MARGIN, 2 FARKAS). That leaves 211 not killed, about 140 of which have not been processed yet.
  - The processed survivors are 73 feasible or unknown, all cp = 0 with e ≤ 2, or cp2 = 1 or 2.
  - I added a second worker pool, r27/zrunB.py, which runs the profiles in reverse order with 4 workers, now that stage2f has freed its CPUs.
- **r28/lp28.py** (all per-root kills so far excluded, plus duality, 7-LP and 6-LP): max = **+965.7**. The support is a stage2e-timeout profile ((2,3,3)×2, (4,4,4)×21, n222 = 9) together with a cp2 = 2 survivor. Both are still waiting for zrun.
- **P3 certificate:** bb28 with priority branching (z, then n, then l, then e) has been running since 07:59 with a 50,000-node cap. It has not finished, so P3 stays IP-only (two encodings).

## Round 29

### 29.1 (08:20 PST) Independent CP-SAT check of the IP kills; agy briefed
- I installed OR-Tools 9.15 into the existing /var/tmp venv with pip, which was allowed earlier.
- **r29/cpsat29.py:** re-solves every zrun/zrunB kill with CP-SAT on the same gen27 z-model. CP-SAT is an exact-integer solver, so this is independent of HiGHS's floating-point MILP. The model code itself is shared.
  - So far 171 of 340 profiles are **infeasible in CP-SAT as well**, with 0 disagreements.
- **bb28 on P3:** hit its 50,001-node cap after 957 s, with 24,963 leaves exactly certified. The tree is too large to finish, so P3 is now covered by HiGHS (two encodings) plus the CP-SAT check.
- **agy:** the single tmux session agy26 has been briefed with notes/neon28/BRIEF_29_agy.md, covering Family A (cp = e = 0) and Family B (cp2 ≥ 1). Its answer is pending.

### 29.2 (08:39 PST) CP-SAT confirms all 340 IP kills; agy Theorems 1 and 2 verified; residual down to 45
- **cpsat29 FINAL:** all 340 zrun/zrunB kills are **INFEASIBLE in CP-SAT as well** (exact integer arithmetic, a different solver from HiGHS), with 0 disagreements.
  - Caveat: both solvers read the same gen27 model, so a modelling error would be shared. The model's constraints are the proved items listed in gen27/gen_exact.
  - Kills made after this point are confirmed inside loop29.
- **agy ANSWER_29** (notes/neon28/ANSWER_29_agy.md). I verified Theorems 1 and 2 line by line. Theorem 3 is not yet checked or used.
  - **(★')** is the rewrite of (★) with D_i(x) = Σ_{x'∈N(x)∩N4} δ_{x'}(i), using the clique rule to get f_{x'}(i) = 1 + δ.
  - I checked that (★) also holds when cp2 > 0, with β exactly as defined.
  - **Theorem 1 (VERIFIED).** Hypotheses: e = 0, cp3 = 0, all w ≤ 4, and some (2,4,4) vertex x0. Then n_{w=4} ≥ 17 − cp2. If cp2 = 0, also Σ(6−m)Δ ≥ 20 (≥ 28 when f = (3,1)).
    - Steps checked: D_i(x0) = 0 because x0's N4-neighbours have k ≥ 4 = w. Each p(y_r) = 1 and the parents z_r are distinct. B = Σβ ≤ cp2, since each p=2 vertex is counted at most once.
    - The bounds (1) and (2) at each y_r give a_{w=4}(r) ≥ 4 − B_r. The A_r are disjoint.
    - The equality case forces j' ∉ S(x) and D_{j'}(x) ≥ 3 − f_{x0}(j'). The double count over A excludes x0 (no triangles).
  - **Theorem 2 (VERIFIED).** Hypotheses: cp = e = 0, and the only types are (2,2,2), (3,3,3), (3,4,4), (4,4,4). Then n_(3,4,4) ∉ {1,2,3,4}.
    - I checked (4), Lemma 2a (all four cases), Lemma 2b (all five cases), Case A including the |W| = 4 pigeonhole step, and Case B for K2, P3, P4 and 2K2 with the Type I/II split.
  - **r29/thm29.py** implements both filters. Among the duality-alive profiles, Theorem 1 kills 3726 and Theorem 2 kills 244.
- **Merged residual (r28/merge28.py):** 463 of 508 killed. By first kill kind: 232 IP (HiGHS + CP-SAT), 200 HAND-T1, 24 HAND-T2, 5 MARGIN, 2 FARKAS.
  - **45 remain:** 28 with cp = e = 0, 9 with cp2 = 2, 4 with e = 1, 4 with cp2 = 1. A few have not been processed by zrun yet.
- **loop29** (column generation, before the Theorem 1/2 filters were added): the LP max fell from 491 to 274 to 246. Its next iterations pick up the filters.

### 29.3 (08:41 PST) agy Theorem 3A verified; (6-eq) added to the LP; LP max +228
- **agy Theorem 3A (6-eq): VERIFIED.**
  - Statement: 4Σc6 = Σ_v [Σ_{x,i} C(f_x(i),2) + P2same + Q2]. It needs neither the L(G)^4 hypothesis nor N5 = ∅.
  - A 6-cycle through u_i that avoids v has the form u_i z1 y1 w y2 z2 with z ∈ N2^(i) and y ∈ N3^(i). The vertex w ∉ N2^(i) by C4-freeness. So w ∈ N4 (C(f,2) terms), w ∈ N3 (two lateral edges, at most 3·C(e,2)), or w ∈ N2 outside branch i (both y have p ≥ 2, at most C(cp2+cp3,2) + C(cp3,2)).
  - lp28 now carries the sharpened forward row 4c6 − Σ min C(f,2) and the reverse row Σ max C(f,2) + 3C(e,2) + C(cp2+cp3,2) + C(cp3,2) − 4c6. Min and max are taken over f-vectors with f ≤ 3.
- **Theorem 3B** (N1-coupling, e.g. Σ_i e(u_i) = R(v) at e = 0 roots): read but not yet verified. It needs an edge-frequency LP to use.
- **lp28** with all per-root kills (Farkas, (★) corollary, Thm 1, Thm 2, IP) excluded, plus duality, 7-LP, 6-LP forward and reverse: max = **+228.1**, down from 491.
  - The support is a cp = 0 survivor ((2,3,3)×2, (3,4,4)×1, (4,4,4)×16, n222 = 5, Mub 357), a cp2 = 2 survivor (Mub 113), the pure e = 6 profile (Mub −20.9), and a stage2e-killed cp2 = 2 profile.
- agy was sent the 45-profile residual (RESIDUAL_29.txt) asking for extensions of Theorems 1 and 2. Its answer ANSWER_29b is pending.

### 29.4 (08:47 PST) Status at report time
- **zrun and zrunB have now covered all 508 profiles**; their runs overlap from both ends.
- **Final merge:** 464 of 508 killed. **44 remain:** 27 with cp = e = 0, 9 with cp2 = 2, 4 with e = 1, 4 with cp2 = 1. They are listed in r28/residual45.txt, now 44 since one more was killed.
  - Several of these are 'unknown' (IP time cap of 240 s) rather than feasible.
- **loop29** iteration 2: two survivors were left 'unknown' at the 240 s cap, and one stage2e-killed cp2 = 2 partner was killed (HiGHS and CP-SAT).
- **gen_run** is still at 70 of 508. It is superseded by zrun (gen27 is stronger), but I am leaving it to run as instructed.
- agy's ANSWER_29b is still pending.

## Round 30 (no more installs: they are a reserved gate; the existing OR-Tools is still in use until Derek decides)

### 30.1 (08:50 PST) Theorem 3B verified; adjacent-root-pair LP; agy hit its quota
- **agy:** it hit "Individual quota reached … resets in 2h30m". ANSWER_29b was never written. No credits were bought, as the rules say.
- **agy Theorem 3B: VERIFIED** by me. Setting: a root with e(v) = 0, N5 = ∅ at every root (true for all k = 4 profiles), any cp.
  - N1(u_i) = {v} ∪ N2^(i). N2(u_i) = (N1 \ u_i) ∪ N3^(i), because N2 is independent and C4-freeness stops z ∈ N2^(i) from seeing u_j.
  - N3(u_i) = A_i ⊔ B_i, with A_i = N2 \ N2^(i) and B_i = {x ∈ N4 : i ∈ S(x)}. Since e = 0, the non-N2 neighbours of N3^(i) are exactly B_i.
  - A_i is independent and has no edges to B_i (N2 and N4 are not adjacent). So E(N3(u_i)) = {ab ∈ E44 : i ∈ S(a) ∩ S(b)}. Summing over i gives **Σ_i e(u_i) = Σ_{ab}(k_a + k_b − 6) = R(v)**.
  - N4(u_i) = C_i ⊔ D_i is bipartite: C_i is independent because e = 0, and D_i is independent by the clique rule. Every x ∈ D_i has m_{u_i}(x) = 6 − m_v(x).
  - If cp = 0, then cp_r(u_i) = #{x : f_x(i) = r}. Each z ∈ A_i has a single parent u_j, and x ∈ B_i has exactly f_x(i) parents in N3^(i).
- **r30/lp30.py:** lp28 plus pair coupling aggregated over 14 neighbour classes (cp2, cp3, e). Variables Y[c,c'] are edge fractions.
  - Constraints: (Y1) row sums equal class mass; (Y2) symmetry; (Y3) Σ_c' Y[c,c'] e(c') = Σ_{p∈c} π_p R(p)/6 for every e = 0 class; (Y4) at the cp = e = 0 class, Σ Y·cp_r lies in [Σπ lo_r/6, Σπ hi_r/6].
  - These are sound aggregations of per-root equalities. **max = +176.0**, down from 228.
  - Support: a cp = e = 0 profile ((3,4,4)×6, (4,4,4)×11, n222 = 5; Mub 381, IP 'unknown'). Its neighbours are classes (0,0,0), (2,0,0) and (1,0,2).
- **r30/gen30.py:** gen28 with an exact D-budget. Sum over clean-surrounded y of wt(pattern) ≤ T = Σ(6 − m)(w − k), where wt = Σ_x Σ_{i∉S(x)} (m_x − 1 − c_i)^+ / m_x. This is sound because D_i(x) is at least the average need over the m_x neighbours of x, and Σ D ≤ T. The LP-mode run on the 27 cp = e = 0 residual profiles has started.

### 30.2 Plan for exportable certificates of the IP kills (plan only, not executed)
1. **Independent re-encoding.** Write a fresh model directly from the proved statements (G1–G4, A1–A4, (★')), in a separate file that does not import gen27. Solve it with CP-SAT, and check separately whether the installed CP-SAT can emit an independently checkable proof log. A cheaper option is to compare the two models' infeasibility on every case. This guards against modelling errors that a shared model would hide.
2. **Certificates.** For each IP kill, export a branch tree whose leaves are LPs, each with an exact rational Farkas certificate (bb28 already does the leaf check), plus a small checker in pure Python Fractions.
   - bb28's plain depth-first search blew up on P3 (more than 50k nodes). Fixes to try: branch on CP-SAT's decisions, take the tree from HiGHS's own B&B log, or add strong valid cuts (Chvátal–Gomory with exact rational multipliers) so that most cases die at the root LP.
3. **Priority.** Certify the kills that a closure argument actually needs first (support-relevant profiles from the final LP), not all 400+.
- gen30's first run crashed with out-of-memory: a dense 466 × 713k matrix. It is now rebuilt with sparse rows and rerunning in LP mode on the 27 cp = e = 0 residual profiles.

### 30.3 (09:14 PST) Status at report time
- **gen30, LP mode:** the first of the 27 profiles has used about 10 CPU-minutes and has not finished. The model has 713k pattern variables.
  - It needs a smaller formulation, for example patterns aggregated up to the stabiliser of the support data, or (B) imposed through x-level need variables instead of y-patterns. It keeps running in the background.
- **(★) at e = 1 (my derivation; not yet used in code).** With a single lateral edge y1y2, the proof of (★) goes through unchanged for every pair (x,y) with y ∉ {y1,y2} and x ∉ N(y1) ∪ N(y2). The e = 0 assumption is used at exactly three places, and each needs y ∈ {y1,y2} or x adjacent to y1 or y2.
  - So gen30 extends to e = 1 by allowing at most 2 + Σ_{x∈N(y1,y2)∩N4} (m_x − 1) ≤ 42 extra unconstrained y.
- **cp2 families:** mode-1 types such as (3,2,3,1) have w = k but m = k − 1, so (★') needs m − 1 rather than k − 1. They also need β slack, which is nonzero only at y_a and its at most 8 siblings per p=2 vertex. So patterns must carry (S, m), and up to 9·cp2 exception y must be allowed. This is not built yet.
- Theorem 1 beyond w ≤ 4 and Theorem 2 with (2,3,3) types (hand extensions) were not attempted this round. agy was unavailable (quota).

## Round 31

### 31.1 (09:39 PST) gen30 solved by column generation (cg31); local check of Theorem 2 with (2,3,3)
- **cg31 = gen30 solved by column generation** (scripts/lat2t/r31/gen31.py and cg31.py). Nothing was installed; it uses HiGHS through scipy in venv_opt.
  - Pattern columns are priced per branch by mapping branch 0 to branch j with the transposition sigma(j,·).
  - It runs Phase 1 (minimise total artificial slack). If the optimum is positive after full pricing (min reduced cost ≥ 0), the LP is infeasible, and so is the IP.
  - Speed: about 2 s per V2 placement, against about 18 s for the full 713k-column LP (once the placement is fixed, the full LP itself turns out to be fine; the earlier slowness came from the binary z placement variables). A whole profile with 52 placements takes about 100 s.
  - **Validation (val31.py):** cg31 and the full-pattern gen30 LP agree on profile 0 placements 0 and 1 and on profile 1 placement 0 (all infeasible).
- **run31 on the 27 cp=e=0 residual profiles** is still running. So far: 6 FEASIBLE and 1 KILLED.
  - Killed: n222=5, (2,4,4)×1, (3,5,5)×1, (4,4,4)×14. All 132 placements are LP-infeasible. Kill kind: **LP (column generation)**. The certificate is the Phase-1 dual and is not exported yet.
  - Conclusion: the averaged D-budget relaxation (gen30) is too weak for most survivors.
- **gen31b/cg31b** add patterns with exactly one non-clean neighbour, with F computed exactly from the f-vectors. The untidy count drops to ½Σ_noncl m n. On profile 0's last placement it is **still feasible** (Phase 1 = 0 after 13.7k columns), so this is not a closer either.
- **Theorem 2 with (2,3,3), done by hand plus brute force** (t2ext.py, t2ext_b.py: full enumeration of the 4-sets A at y, using only (★'), the F-sum and the D-capacities).
  - New facts, by hand:
    - A (2,3,3) vertex has only (4,4,4) N4-neighbours (clique rule, the complement has size 4), so D(x) = 0 for every (2,3,3) vertex.
    - A supplier x' gives at most 1 unit of D to each A_r. Two neighbours of x' inside A_r would form the 4-cycle x'-x-y_r-x''.
  - Brute force: agy's **Lemma 2a is reproduced** (minimum demand 3 on A_r) and **still holds when (2,3,3) types are allowed**.
  - For x0 of type (2,3,3): the minimum demand is 2 at each of its two y's in the doubled branch, and 0 at the y in its other branch.
  - Consequence: Case A of Theorem 2 extends verbatim to the family with (2,3,3) (x0 ∈ W3 with deg_H = 0 needs ≥ 3 distinct suppliers, so |W| ≥ 4).
  - The residual (2,3,3) profiles have |W| = n233 + n344 ∈ {4..7}, beyond what Theorem 2's counting reaches. **No new kill.** A finite search over W-configurations is needed; it is next.
- agy: quota resets around 11:20, so no session this round.

## Round 32

### 32.1 (box 09:56 PST) run31 results; exact Farkas certificates for cg31 kills; gen32 started
- **run31 e=0** (cg31 = gen30 by column generation): 12 of 27 profiles done, with **2 KILLED** and 10 feasible.
  - Killed (a): n222=5, (2,4,4)×1, (3,5,5)×1, (4,4,4)×14. All 132 placements infeasible.
  - Killed (b): n222=5, (2,4,4)×1, (3,4,4)×2, (4,4,4)×12, (4,5,5)×1. All 132 placements infeasible.
- **run31 e=1** (extra=42): 3 of 4 profiles done, all feasible.
- **Exact certificates (cert32.py).** For each placement:
  - Rerun cg31, round the final Phase-1 duals (λ for = rows, μ ≤ 0 for ≤ rows) to multiples of 1/D with D ∈ {60, 720, 5040, 10^6}.
  - Check in exact rationals over ALL pattern columns (re-enumerated with exact weights; not only the generated ones): h = Aeqᵀλ + Aubᵀμ, h_j ≤ 0 on every column with u = ∞, and val = λ·b + μ·c − Σ_{h_j>0} h_j u_j > 0.
  - Pattern u = 25 comes from (Y2). Patterns with exact weight > T are dropped, which is IP-valid because wt·q ≤ T forces q = 0.
  - Results for profile (a): 78 of 132 placements certified so far, with val ∈ [1.43, 8.8] and D ∈ {60, 720, 5040}. No failures. Files are in scripts/lat2t/r31/certs32/*.json. Profile (b) is queued.
  - **Kind: FARKAS-CG**, i.e. an exact Farkas certificate for the gen30 relaxation as encoded by gen31.build. The checker reuses gen31.build for the matrix, so it is not an independent re-encoding.
- **gen32** (exact-pattern class LP, no averaging, no untidy y): classes (type, S, f, D-vector), per-branch D-supply rows, pattern pricing by MIP. Sound by the facts in its header.
  - It is slow: about 90 s per CG iteration (6 pricing MIPs over about 875 classes). It is running on profile 0 as a test (g32_test.log).

### 32.2 (box 09:59 PST) Status at report time
- cert32 profile (a): 119 of 132 placements certified, none failed. Profile (b) is queued behind it.
- gen32 now has the clique-rule filter: D = 0 for a type with k when no non-clean type has k' ≥ 6−k. This gives D = 0 for (2,3,3) and (2,2,2) in the (2,3,3) family, which is the new hand fact used. Class counts are 212 to 2455.
  - It is running on the 13 cp=e=0 profiles that contain (2,3,3) (g32_233.log), and on profile #7 with 212 classes (g32_233_7.log).
  - Column generation adds 1 column per branch per iteration and stalls: Phase 1 was 319.8 after 33 iterations on #7. It needs multi-column pricing, e.g. several MIP solves with no-good cuts, or enumeration restricted to D=0 classes. **No verdict yet.**
- The explicit W-arrangement search (item 2) is not built yet. gen32 is its class-level relaxation. The plan is to fix the W arrangement (supports, doubled branches, the H graph among the (3,4,4) vertices, and which (4,4,4) gets which D-unit, enumerated up to S6), pin the corresponding n-classes in gen32, and add the at-most-one-unit-per-A_r rule.

## Round 33

### 33.1 (box 10:15 PST) Both cg31 kills fully certified; gen32 pricing fixed; first gen32d kill
- **cert32: kills (a) and (b) are certified on all 132 + 132 placements** (264 JSON files in r31/certs32).
  - The 3 + 1 placements that failed at first (a: 70, 85, 109; b: 121) failed because rounding left a tiny positive h_j on a column with u = ∞.
  - Fix: use implied finite bounds, each read off a model row: n_c ≤ type count, e ≤ 6·type count, a_j ≤ 25, u ≤ 125. After that all 4 certify (the smallest margin is val = 0.19 on b/121).
  - Kind FARKAS-CG, exact rationals, for the gen30 relaxation as encoded by gen31.build. The checker reuses that builder.
- **gen32b:** exact enumeration pricing with top-200 columns per branch per round.
  - Every 5-multiset of geometries (type, S, f) containing j is enumerated once (5–11M) and mapped by σ_j. For a fixed multiset, F is fixed, and each member takes its best valid D-variant independently, so the pricing is exact.
  - About 3 to 12 s per CG iteration (the earlier MIP pricing took about 90 s per iteration and added one column per branch).
- **gen32c** adds the pinned-supply rows (PS): for each branch i and missing set M ∋ i, Σ_{M_c=M} n_c D_c(i) ≤ Σ_{c' non-clean, S_c' ⊇ M} n_c' (6−m_c') δ_c'(i). This is the clique rule at the supplier level.
- **gen32d** adds the one-unit-per-A_r rule (AR) as pattern validity: Σ_{x∈P} ⌈|D(x)|/Dmax⌉ ≤ N_W − #(non-clean in P). This is girth 6: no triangle x'-x-y, and no 4-cycle x'-x1-y-x2. Pricing is still exact, via a knapsack DP over the levels.
  - Profile #7 of the 13 (2,3,3) profiles, n222=4, (2,3,3)×1, (2,4,4)×2, (4,4,4)×12, (5,5,5)×1: gen32b and gen32c both say FEASIBLE; **gen32d says INFEASIBLE** (Phase 1 = 0.675 after full exact pricing). Kind: LP-CG; the certificate is not exported yet.
  - gen32d is running on all 13 (2,3,3) profiles in 3 parallel streams (g32d_*.log).

### 33.2 (box 10:25 PST) gen32d kill #7 certified exactly; status at report time
- **cert33.py** gives exact Farkas certificates for gen32d.
  - Round the duals to 1/Dd and compute h exactly for every n column (box n_c ≤ type count).
  - For the patterns of each branch j, compute exactly (integer knapsack DP over the full AR-valid enumeration) δ_j = max over all valid patterns of h.
  - Lower λ_Q(j) by δ_j⁺, so every pattern has h ≤ 0. The cost is 25·δ_j⁺ in val. Certified if val > 0.
- **Profile #7: certified, Dd = 720, val = 27/40 = 0.675.** Kind FARKAS-CG (gen32d model).
- **Residual: 44 → 41** (kills a, b and #7; listed in r31/kills33.json).
- run31 is finished for e=1: all 4 profiles feasible under cg31 with extra = 42.
- gen32d is still running on the other 12 (2,3,3) profiles: about 100 s per CG iteration under load (load average 11–14 on 8 cores), Phase 1 falling (e.g. 396 → 220 at iteration 4). Verdicts will need roughly 20–30 more iterations each.
- agy: not run. Box time is 10:25, before the 11:20 quota reset.

## Round 34

### 34.1 (box 10:36 PST) Load cleanup; gen34 (gen32d for all cp=0 survivors and for e=1)
- **Stopped:** the 4 `gen_run.py 4 900 lp` processes (r26, running 3.5 h). Their gen_exact LP verdicts are superseded by merge28 (r28_verdicts) and the r31–r33 kills, so nothing in the residual depends on them.
- **Already gone (not stopped by me in this round):** `run31.py 0` stopped after 13 of 27 profiles, and val31 is no longer running (the last line is still the 3 AGREE checks). Both are superseded by gen32d/gen34. loop29 was not running.
- **Not touched:** tosrun.py and ltsym.py under /var/tmp/wide (not mine), and the idle agy process.
- **gen34.py** = the gen32d model (exact patterns + PS + AR) with hybrid pricing:
  - Cheap exact enumeration over multisets with at most 2 non-clean members.
  - Then an **exact MIP** over all classes, with (★') validity, AR as the linear row Σ z_c(lev_c + [non-clean]) ≤ N_W, and per-type multiplicity ≤ count (pattern members are distinct vertices). Solved with gap 0.
  - 'infeasible' only if the MIP proves no column with rc < −1e-7 on every branch.
  - **e=1:** at most 44 free y (the 42 of 30.3 plus y1, y2), via a_j and u_{j,c} with Σu ≤ 5a_j and Σa ≤ 44.
  - Running on the 12 non-(2,3,3) cp=e=0 survivors (g34_t4.log, g34_non233.log) and the 4 e=1 profiles (g34_e1.log).
- gen32d on the 12 (2,3,3) profiles: Phase 1 at 118 / 174 / 310 in the three streams. No verdicts yet.

### 34.2 (box 10:45 PST) e=1 results; memory incident; correction
- **Correction to 34.1:** the bound in 30.3 is 2 + Σ(m_x − 1) ≤ 42, which already counts y1 and y2. So extra = 44 is looser than needed (still sound).
- **gen34 on e=1: all 4 profiles FEASIBLE** (3–4 CG rounds). With 44 fully free y the relaxation is too weak.
  - Next step: a free y ∉ {y1,y2} still satisfies (★') for its members x ∉ N(y1) ∪ N(y2). So use 'semi-free' patterns instead of fully free y, plus exact counts of N(y1), N(y2).
- **Memory incident:** gen34's first launch on non-(2,3,3) profile 0 (115 geometries; the R=2 heuristic enumeration took more than 3 GB) hit OOM. The OOM killer also took some chrome processes belonging to the box browser, and later gen34 profile 4 died too.
  - Fix: the heuristic multiset cap is now 5M in total, and jobs run with OMP_NUM_THREADS=1 (each numpy process had 18 threads).
  - gen34 non-(2,3,3) is running sequentially in one process; profile 4 is chained after it.
- gen32d (2,3,3) streams: Phase 1 at 22.8 / 147 / 286.

### 34.3 (box 10:58 PST) Status at report time
- **Verdicts so far (none is a kill):**
  - gen32d (2,3,3) #0 = (2,3,3)×1, (3,4,4)×3, (4,4,4)×12: FEASIBLE.
  - gen32d (2,3,3) #2 = (2,3,3)×1, (3,4,4)×4, (4,4,4)×11: FEASIBLE.
  - gen34 non-(2,3,3) #4 = (3,4,4)×6, (4,4,4)×9, n222 = 3: FEASIBLE (the profile 4 run had in fact finished; g34_t4.log).
  - gen34 e=1: all 4 FEASIBLE (44 free y).
  - Note: gen32d's enumeration does not apply per-type multiplicity (a pattern may use a type more times than its count). gen34 does apply it, so it is strictly stronger, and the gen32d-feasible (2,3,3) profiles should be re-run under gen34.
- **gen34 non-(2,3,3) #0** = (3,4,4)×2, (3,5,5)×2, (4,4,4)×11: the heuristic pricing has converged with **Phase 1 = 4.0 > 0**. The exact MIP pricing round is now running and will decide it.
- Still running: gen32d (2,3,3) #4, #5, #6 (Phase 1 at 280 / 104 / …), then #9, #10, #11, #1, #3, #8, #12, followed by gen34 on the remaining non-(2,3,3) profiles.
- Residual is unchanged at 41. agy is not run yet (box time is before the 11:20 reset).

## Round 35

### 35.1 (box 11:08 PST) gen34 on the (2,3,3) profiles; e=1 partly-free model (gen35e1); agy brief ready
- **Stopped the gen32d streams.** gen34 is strictly stronger (it adds per-type multiplicity in patterns). The gen32d kill #7 already has its certificate.
  - gen34 is running on all 12 (2,3,3) profiles in 2 streams (g34_233a/b.log), with OMP_NUM_THREADS=1 and about 1 GB each.
- **gen35e1.py: e=1 without free y.**
  - Setup: the lateral edge y1y2 lies in branches j1 ≠ j2 (the same branch would give a C3 or C5); take j1 = 0, j2 = 1 by symmetry. X* = N4-neighbours of y1 and y2 is exactly 8 vertices (4 + 4, distinct by triangle-freeness). They are modelled as tagged class copies s1 (0 ∈ S) and s2 (1 ∈ S), with Σ n(s1) = Σ n(s2) = 4.
  - Every y ∉ {y1,y2} gets an exact pattern. (★') applies to its untagged members (30.3); tagged members are exempt but count in F. A pattern has at most 1 s1 member and at most 1 s2 member (otherwise a 4-cycle through y1 or y2).
  - Linking subtracts the edges to y1 and y2; Q(0) = Q(1) = 24.
  - This replaces the 42 allowance entirely. The 42 of 30.3 already included y1 and y2, so the 44 used in round 34 was loose but sound.
  - Running on the 4 e=1 profiles (g35e1.log).
- **non-(2,3,3) #0:** the exact MIP round is still running (gen34 MIP, 300 s cap per branch).
- **agy:** the brief file RESIDUAL_35.txt (41 profiles) is written in /workspace/e934_agy26. The quota resets at box time about 11:20, so the session is not started yet.

### 35.2 (box 11:22 PST) Checkpoint
- **agy:** the quota had reset. One interactive session (agy26, tmux send-keys) received BRIEF_35.md: (A) Theorem 1 for w>4, (B) cp2 families with mode-1/2 types, (C) Theorem 2 past |W|=4. It is working; ANSWER_35.md is not written yet.
- **gen34 (2,3,3) #0: FEASIBLE** (16 rounds), matching gen32d. Per-type multiplicity does not kill it.
- **gen35e1 e=1 #3** = (2,4,4)×3, (4,4,4)×11: Phase 1 at 3.07 after one exact-MIP round (6 new columns) and back to the heuristic. Still undecided.
- **non-(2,3,3) #0:** the exact-MIP round has been running for more than 30 process-minutes (1525 classes). Undecided.

### 35.3 (box 11:30 PST) agy ANSWER_35: Theorem 3 (e=1) and the global R = 0 step VERIFIED; residual 41 → 14
- agy (one interactive session) wrote ANSWER_35.md (copied to notes/neon28/ANSWER_35_agy.md). It claims all 41 profiles die. I have verified two parts line by line so far.
- **Lemma 3a, (★_{e=1}): VERIFIED.** F_i(y) + D_i(x) + ε_i(x) ≥ m_x − 1 for (y,i) ∉ {(y*,b**),(y**,b*)}, with ε_i(x) = 1 iff x~y* and i = b**, or x~y** and i = b*.
  - I checked each of the 4 distance cases (u_i x, u_i y, z x, z y), including:
    - b* ≠ b** (C3/C5).
    - Only the lateral edge can make d(u_i,y) = 3.
    - w2 ∈ N4 paths hit at most (6−m)+D_i(x) vertices z (clique rule: f_{w2}(i) = 1 + δ).
    - w2 ∈ N3 needs w1w2 = y*y**, which gives ε.
    - In the z–y case, w2 ∉ N3 (two lateral edges) and w2 ∉ N2 (cp = 0).
- **Theorem 3 (x0 = (2,4,4), cp = 0, e = 1, m ≤ 4, n4 = 14 ⇒ Σ_{x'≠x0}(6−m)Δ ≥ 11): VERIFIED.**
  - D(x0) = 0, since x0's N4-neighbours are (4,4,4).
  - Case 1: no defect, so a4(r) = 4 for all r, giving n4 ≥ 17.
  - Case 2, subcase b** = 2: |A4| = 3 gives f(2)+12 > f(2)+9.
  - Case 2, subcase b** = 3, at y*: equality forces D_2 ≥ 3 − f(2) on A4.
  - Case 2, subcase b** = 3, at y_r: a4(r) ≥ 3, and at most one r has a4 = 4.
  - The defect facts: no x ∈ A_r is adjacent to y* (C4), and at most one is adjacent to y** (C4).
  - I re-derived all 8 S_r bounds (4/8, 2/5, 3/6, 2/4) from the equality and slack cases. The totals are 11 / 19 / 16 for f = (2,2) / (3,1) / (1,3), and A-vertices are not adjacent to x0 (C3).
  - Lines 25–28 have Σ_{x'≠x0}(6−m)Δ = 6, 8, 8, 8, all < 11, so **all 4 e=1 profiles are dead (HAND-T35.3)**.
- **Global step (Theorem 5 Step 2): VERIFIED.** Every e ≥ 2 profile was already dead, and now every e = 1 profile is dead too, so every root has e = 0. Theorem 3B (verified 30.1) gives Σ_i e(u_i) = R(v), so **R(v) = 0 at every root**.
  - My own computation of R = Σ(6−m)(k−3) on RESIDUAL_35 (my numbers differ slightly from agy's listed values but are nonzero for the same lines) kills **lines 1–9, 11–17, 19–21, 23, 29, 31, 32 (27 profiles)**. This includes (3,4,4)×6, (4,4,4)×9 and (3,4,4)×6, (4,4,4)×11.
- **Residual if the above holds: 14 profiles.** These are lines 10, 18, 22, 24 (cp = e = 0, R = 0) and lines 30, 33–41 (cp2 ∈ {1,2}, R = 0).
  - agy's claimed kills for them: Theorem 1 Conclusion 1/2 (10, 18), Theorem 2 for (3,5,5) (22, 24), Proposition 4 ((3,1,3,2) is impossible at cp3 = 0: 34, 36, 39), and Theorem 5 Steps 3–4 (n_{m=2} counting via 3B and a mod-3 count with 433: 30, 33, 35, 37, 38, 40, 41).
  - **None of these are verified yet.** They are next.
- gen34 non-(2,3,3) #0 ended **stalled** (the exact MIP hit its time cap without proof). That profile (line 23) is now dead by R = 2 anyway.

## Round 36
- **36.1 (11:45 PST): per-piece verification of agy ANSWER_35 residual pieces (my own, line by line).** Kill kind for every item: **hand proof.**
  - **Theorem 5 Step 3 (lines 33, 35, 37): HOLDS.** For x ∈ D_i (i ∉ S(x)), the N₃(v)-neighbours of x lie in C_i ⊆ N₄(u_i), and the N₄(v)-neighbours lie in B_i ⊆ N₃(u_i) (clique rule). So m_{u_i}(x) = 6 − m_v(x), and Σ_i n_{m=4}(u_i) ≥ 3·n_{m=2}(v). Survivors have n_{m=4} ≤ 3, so n_{m=2} ∈ {8, 7, 7} dies. **Global; it depends on** lines 10, 18, 22, 24, 34, 36, 39 being killed first (no circularity: those are single-root kills).
  - **Theorem 5 Step 4 (lines 30, 38, 40, 41): HOLDS.** Line 30 has c₆ = 1, P2same = 0 (e = 0) and Q2 = 0 (needs two p ≥ 2 vertices), with 7 vertices f = (2,1,1), so Σc₆(u_i) = 9. V2 roots have c₆ = 2 and n_{m=2} = 6, so every neighbour is in V1. Then 3|V1| = 6|V2| and |V1| + |V2| = 433 give 3 | 433, a contradiction. n111 = n222 = 0 checked.
  - **Proposition 4 (lines 34, 36, 39): HOLDS.** w = Σ_{y∈N(x)∩N₃} p(y) ≤ m + cp-excess ≤ 2 at m = 1, cp₃ = 0, so (3,1,3,2) (w = 3) is impossible. This was an over-inclusion in gen27, which is harmless.
  - **Theorem 1, w = 5 (lines 18, 10): HOLDS.** Line 18: 16 < 17. Line 10: d₀ = 1, S_r bounds 4/8 and 2/5, totals 14/21, Σ(6−m)Δ excluding x₀, x₅ = 9 < 14.
  - **Theorem 2, (3,5,5) (lines 22, 24): HOLDS.** Line 22: n₄ = 15 < 16. Line 24: d₅ ∈ {0, 1} contradictions; d₅ = 2 gives x₅ ~ x₅*; the V2–V4 bipartite bound gives a single T; subcases give 3 ≥ 4 and 3 ≥ 6.
- **36.2 (11:46 PST): agy adversarial referee (one interactive tmux session; notes/neon28/BRIEF_36_attack.md → ATTACK_36_agy.md).** It found no internal flaw in any piece.
  - **Wording repairs, each checked by me:**
    - Theorem 1 Step 3 and Theorem 3 should say "m_v ≤ 2", not "= 2". An m_v = 1 vertex contributes 0, so the bound is unaffected.
    - Theorem 2 needs one sentence: x₅′ = x₅* forces S(x₅*) = [6] ∖ S(x₅), so d₅ = 2, and d₅ = 1 ⇒ x₅′ ≠ x₅*.
  - **Load-bearing hypothesis (suspicion (e)), resolved in scope:** Theorems 3B and 5 need every vertex's profile in the list. "k = 4" is global (n = 437 − k), not a per-root filter, so the enumeration covers every root. The remaining dependence is the soundness of the enumeration caps and of the per-root kills; these are the computer-assisted items.
- **36.3 (11:47 PST): g34_R0 independent check: UNDECIDED.** gen34 on lines 10/18/22/24 (first profile, 2455 classes) is still in column-generation phase 1 (it 13, phase-1 objective 165, falling; 568 s). It gives no verdict yet, so the single-root kills of those lines rest on the hand proofs only. It keeps running at OMP_NUM_THREADS=1.
- **36.4: closure note notes/CLOSURE_1299.md written.** It covers the 6-regular H = G case at (4, 6), |E| ≤ 1296, with the full dependency chain. **Label: PARTIAL.** Blockers:
  - The 233 IP kills have no exportable certificates.
  - The 5 MARGIN kills need exact-rational checks.
  - Enumeration completeness is computer-assisted (two independent codes agree).
  - Scope: non-regular H and H ⊊ G (stability) are still OPEN, so general Δ = 6 is not closed.

## Round 37
- **37.0 (11:55 PST): CORRECTION to 36.2 and 36.4 (my error).** I wrote that the complete-list hypothesis "holds by construction". It does not.
  - The 508 profiles are the duality-alive **Stage 1/2 margin survivors**. Stage 1/2 kills (and MARGIN) are summed-inequality kills (r21/g6_stage1.py header; merge28 "not per-root"). So a root of G may carry a margin-killed profile, e.g. one with e ≥ 1.
  - Therefore Theorem 3B's global use ("every root has e = 0 ⇒ R = 0", 23 lines) and Theorem 5 Steps 3–4 (7 lines) are **not established**.
  - The single-root kills stand: Theorem 3 (25–28), Theorem 1 (10, 18), Theorem 2 (22, 24), Proposition 4 (34, 36, 39).
  - **Per-root residual: 30 lines. 1299 at girth 6: OPEN.**
  - Correct closure scheme: each of the 508 profiles is excluded per root, so that every root is margin-negative, which contradicts the summed inequality. Consequently the 42 IP+MARGIN and 5 MARGIN-only profiles need no per-root certificate; the 191 IP-only kills do.
- **37.1 (11:56 PST): ERRATUM_35.md** (pointer added at the top of ANSWER_35_agy.md). Cleveland pointed out that ANSWER_35 Step 1 overstates the hand kills ("10–18, 20–28"). The true hand kills are 10, 18, 22, 24, 25–28, 34, 36, 39; lines 11–17, 20, 21, 23 are R-kills.
  - Correct order: Theorem 3 → Theorem 3B (R = 0) → Theorem 1 / Theorem 2 / Proposition 4 → Theorem 5 Step 3 → Step 4.
  - Cleveland independently confirmed Theorem 5 Step 4 (board thread thr_c03248eb). This is recorded in CLOSURE_1299.md, the version of record, together with the 37.0 caveat.
- **37.2: certificate pipeline started (r37/).**
  - vmodel37.py is the verifier's model: pure Python and integers only, with no gen27 import; the rows are re-derived (R1–R8).
  - cmp37.py: its rows match gen27.build as signature multisets on 20 sampled profiles (0 diffs).
  - verify37.py is the standalone checker. It uses only fractions, walks the B&B tree, and checks every leaf for exact Farkas infeasibility (with an integer-rounding strengthening when c is integral). It also covers all 15^cp2 anchor tuples via explicit S6 maps.
  - prove37.py is the HiGHS B&B prover that writes the trees (gzip JSON, /var/tmp/e934/r37/certs).
- **37.3 (12:10 PST): checkpoint.**
  - **MARGIN-only (5): all re-killed by stage2f at β = 15 with exactness assertions** (r37/margin37.py, /var/tmp/e934/r37/margin37.log). lhs, LB0, resid, other and Neps are all int or Fraction, and stage2f, the DP and the √ bounds use only integers, Fractions and isqrt brackets. These are summed-margin kills, valid in the corrected closure scheme (37.0), so no per-root certificate is needed.
  - **IP-only (191):** prove37 has written 119 certificates so far, and **117 of 117 pass the standalone verifier** (pure python3, no numpy/scipy). Four profiles (63, 155, 169, 170) hit the 20k-node cap; they are being retried with cap 120k and n-first branching. Certificates are gzip JSON in /var/tmp/e934/r37/certs (about 50 KB each).
  - **agy review of the verifier (notes/neon28/ANSWER_37_agy.md), checked by me:**
    - The model rows R1–R8 are SOUND per root on this data.
    - **Two real verifier holes**, both fixed:
      - a non-integer split point s let a 2-node tree "certify" any model (I reproduced the spoof; it is now rejected);
      - missing certificate files were silently skipped; they now count as FAIL, with a nonzero exit code.
    - Hardening: row indices are range-checked, multipliers must be strings, and NaN/Infinity are rejected.
    - Guards added to vmodel37: never cp2 and cp3 together, cp2 = 2 ⇒ λ2 = 0, mode/anchor consistency, E keys sorted.
    - A comment was corrected: l_i ≤ cp2 + 2cp3 + e is a model fact (from gen27), not implied by the rows.
    - These changes do not alter the rows on this data; the re-verification of all files with the hardened verifier is running.
  - agy's Task B (stability brainstorm, UNVERIFIED) is in the same file.
- **37.4 (12:25 PST): independent AI verification of the round 8/9 constants (record only; this is not peer review).** Bossman's second Neon lane worked at commit e6169177, and the verdict still applies at the current head (R-D board msg_2203b707-..._31 and thr_be5268d2 _9).
  - T3_SQF c₃ = 10⁻¹⁰: PASS, including stress tests. This makes it **twice independently AI-verified** (VERDICT8 + Neon lane 2).
  - c₃ = 10⁻⁹: PASS conditional on Lemma K3 (DS-3 ≤ 20.01) at θ = 1/4. It is thin: it fails at K₃ = 132, with break-even near K₃ ≈ 48.7.
  - LATERAL_2T c₃ = 10⁻⁸: PASS; per-t t = 3..200: PASS; beyond 200 there is only a sketch.
  - Checks reported: 171,005 exact checks with 0 violations; 33/33 SHA256SUMS OK; run_all --full ALL PASS; a 2,081,032-check adversarial audit with 0 violations. That last count rests on the verdict text, because adv_audit.py was not on dominic. The mpmath/numpy/networkx scripts could not run in that lane.
  - Fixed the title/body mismatch in T3_SQF.md (the body still said CANDIDATE). Updated README.md and the PR body.
- **37.5: attack list (in order).**
  1. Finish the IP certificates (11 capped profiles: bigger cap, other branching, or cuts).
  2. Repair the per-root gap of 37.0 (a margin-aware Theorem 3B / Theorem 5, or per-root neighbour checks against the complete duality-alive list).
  3. **Lemma K3 at θ = 1/4** (DS-3 ≤ 20.01), so that c₃ = 10⁻⁹ is unconditional. Margin is thin (break-even ≈ 48.7).
  4. The stability step (agy brainstorm in ANSWER_37_agy.md, UNVERIFIED).
- **37.6 (12:35 PST): certificate status at the end of round 37.**
  - **IP-only kills: 178 of 191 certified and verified** by the hardened standalone verifier (r37/verify_d.log; pure python3 + fractions; exit 1 only because 13 are missing).
    - 13 are uncertified because they hit the B&B cap: indices 63, 74, 75, 98, 99, 155, 169, 170, 171, 173, 177, 187, 188.
    - A retry of 63 at a 120k cap with n-first branching also hit the cap (1400 s). The retry worker is still going through 155/169 at 1 CPU.
    - The certificates are 21 MB on /var/tmp/e934/r37/certs; SHA256 manifest in r37/SHA256SUMS_certs37.txt.
  - **MARGIN-only: 5 of 5** re-killed exactly (37.3). They are summed-margin kills, so no per-root certificate is needed.
  - **IP+MARGIN (42):** these are margin-negative, so no per-root certificate is needed under the 37.0 closure scheme.
  - **Next for the 13:** exact rational Chvátal–Gomory cuts at the root (the verifier already accepts integral-c rounding), symmetry-aware branching on the V2 placement (stabiliser of the anchor), or importing the HiGHS branching sequence.

## Round 38 (1299 stays OPEN)
- **38.1 (12:45 PST): global LP with the per-root facts aggregated (r38/lp38.py). UNVERIFIED; agy review pending.**
  - **Setup:** π ranges over the complete duality-alive list (186,962 profiles, any margin). 182,513 remain after excluding every per-root kill: FARKAS, the (★) corollary, Theorem 1/2 filters, IP kills (178 certified + 13 uncertified, labelled), kills33, Proposition 4 (no mode-2 vertex with m = 1 at cp3 = 0, applied to all profiles) and the residual lines 10, 18, 22, 24, 25–28, 34, 36, 39.
  - **Objective:** max Σπ·Mub.
  - **Rows:**
    - existing: duality, 7-LP, 6-LP forward and reverse;
    - (3B-agg): Σ_{e=0} π R ≤ 6 Σ π e;
    - (S3-agg), for m′ = 1..5: 6 Σ π n_{m=m′} ≥ Σ_{e=0} π Σ_x [m_x = 6 − m′](6 − k_x). This uses x ∈ D_i ⇒ x ∈ N4(u_i) with m_{u_i}(x) = 6 − m_v(x), at e(v) = 0.
  - **Result: max = +93.75, down from 228.1 in lp28.** So it does not close yet. The binding rows are 7-LP and S3agg (m′ = 1).
  - **The support has 5 profiles.** Two of them are stage2-killed and enter with Mub = 0, the weak placeholder bound. refine38.py is computing their true negative margins (stage2f still kills at lhs + s ⇒ Mub = −s). The LP will be re-solved iteratively.
- **38.2 (13:00 PST): margin refinement and the pair LP.**
  - **Iterated refinement** (r38/loop38.sh, refine38.py): the stage2f-killed support profiles get true negative margins between −990 and −1275. That moves the LP max only from 93.75 → 92.24 → 90.16, because the positive mass sits on genuine stage-1/2 survivors (e.g. line 1: (2,3,3)×3, (3,4,4)×3, (4,4,4)×12, Mub 122.7). The loop was interrupted after iteration 2.
  - **Neighbour-sums version** (Peter/Cleveland on board thread c03248eb): this is lp38 itself (the full pre-margin list with aggregated 6-loc, 7-loc, 3B and S3 rows): **feasible, max +90.2.**
  - **c6/e pair LP (r38/lp38p.py), running.** Neighbour labels are (c6, e), 14 of them, with edge variables y[p, L].
    - Per-root rows: Σ_L y = 6π_p; 6-loc as two-sided per-root bounds; Theorem 3B per root (Σ e(L) y = R(p)π_p at e = 0, which also kills R < 0 profiles per root).
    - Plus edge symmetry between label classes.
    - Size: 696,553 rows × 2,737,695 columns, 4.6 GB RSS, with box memory watched.
- **38.3: K3 packet** at /var/tmp/e934/k3_packet/ (README, K3_LEMMA.md, stdlib-only k3_arith.py → PASS, SHA256SUMS OK). It is **not uploaded**, pending Derek's confirmation to Bossman. Open items: the lemma is stated at θ = 0 and needs re-checking at θ = 1/4; stdlib port of the audit not done.
- **38.4: the 13 uncertified IP kills.** Symmetry breaking was added to vmodel37 (sb=True): WLOG a_01 = max pair, then a_02 max among pairs meeting {0,1} once, then a_34 ≥ a_35, a_45. It is valid because the model is invariant under the anchor stabiliser. Re-running with a 60k cap, the first result (177) still hit the cap. **New proof step: needs agy review.**
- **38.5 (13:08 PST): pair LP result: FEASIBLE, max Σπ·Mub = +88.76.** It is lower than lp38 (+93.75 with the same margins), but it does not close 1299 (r38/pair38.log). 1299 stays OPEN.
  - **What the optimum looks like.** π puts 0.37 on line 1 (cp = e = 0, (2,3,3)×3, (3,4,4)×3, (4,4,4)×12; R = 3; Mub 122.7) and 0.25 on a cp2 = 2 survivor ((3,2,3,1)×5, (3,2,4,2), (3,3,4,1); Mub 176.3). These are balanced by margin-killed neighbours:
    - a cp2 = 1 profile with Mub 0, which is still the placeholder and needs refinement;
    - e ≥ 1 roots: (1,0,2,0) with Mub −5.8, and the pure e = 6 profile with Mub −20.9.
  - Line 1's R = 3 is paid by neighbours labelled (0,6), (1,1) and (1,2). Its 6-loc demand is paid by c6 = 1, 2 neighbours.
  - **What the dual says to refine.** Per-root S3 (Step 3) content needs neighbour labels that carry n_{m=4} and n_{m=1} (it is only aggregated now), and the labels with c6 ≥ 1 should be split into exact neighbour profiles, of which there are few. The two Mub = 0 placeholders (172634, 271908) need refine38. Also needed: the actual negative margins of e ≥ 1 neighbours beyond their stage-1 values.
  - **agy is unavailable:** its quota was reached (resets in about 122 h). There was no purchase, so no agy review this round; the new proof steps are UNREVIEWED.
  - **The 13 IP kills:** symmetry-broken reruns of 169, 187, 63, 98 and 177 all hit the 60k cap. Still 178/191 certified.
- **38.6 (13:35 PST): follow-ups.**
  - The two Mub-0 placeholders in the pair-LP support were refined: 172634 and 271908 both get Mub ≤ −1275.
  - **The pair-LP re-solve with these margins was OOM-killed** (my lp38p process only, 4.6 GB anon RSS, global OOM). My memory watchdog had exited before the LP reached its peak. My error; there is no result for the re-solve. Next time it needs an exclusive slot, or a smaller formulation (column generation over profiles).
  - **IP certificates: 155 is now certified** with the symmetry-broken model (sb=True, 1008 leaves). **179 of 191 are verified** by the hardened verifier (r37/verify_e.log). The other 12 symmetry-broken reruns hit the 60k cap, or are still running for 74/75/99/171/173. **The symmetry-breaking lemma is unreviewed by agy (out of quota); I checked it myself.**

## Round 39 (1299 OPEN; memory rule: every LP/IP under prlimit --as=8e9, one big job at a time)
- **39.1 (13:25 PST): refined pair LP by column generation (r38/cg39.py), running.**
  - **Formulation (Dantzig–Wolfe over profiles).** Neighbour label = (c6, e, n_{m=4}, n_{m=1}): 226 labels. The local polytope Y_p is built from per-root facts only:
    - Σ y = 6;
    - 6-loc two-sided;
    - at e(p) = 0: Theorem 3B (Σ e(L)·y = R(p)), and Step 3 per root (Σ n4(L)·y ≥ D4(p) = Σ_{m_x=2}(6 − k_x), Σ n1(L)·y ≥ D1(p) = Σ_{m_x=5}(6 − k_x)).
    - Master: Σλ = 1, duality, the aggregated rows, and edge symmetry between label classes.
  - **Pricing:** one local LP per group (20,421 groups).
  - **Soundness of truncation:** symmetry rows are generated with the columns, and absent rows make a relaxation. So the converged value is a valid upper bound on max Σπ·Mub.
  - **Per-root pair kills:** 3 profiles have an empty Y_p, so they are impossible at any root (neighbour labels range over the per-root-alive list).
  - Memory: about 1 GB.
- **39.2: IP branching priorities** (r37/prio_try39.sh, sequential, 1 CPU): priority lnze on 177 still hits the 20k cap.

### 39.3 Root CG/Gomory cuts for the 12 open IP certificates (13:28 PST)
- `verify37.derive_cut(rows,w,ub)`: a CG cut from multipliers w (w>=0 on <= rows, any sign on = rows, and weights 'u<j>' >= 0 on the bounds x_j <= ub_j); the cut is floor(c).x <= floor(U(w)), valid since x>=0 is integer. Cert format `{'cuts':[w...],'tree':...}`: the verifier re-derives each cut exactly in order (later cuts may use earlier ones). No cut is trusted from the prover.
- Rank-1 single-row cuts (d=2..6) and {0,1/2} row pairs, even with at-upper bound strengthening: **0 violated cuts** at the root of 177. The fractional LP point sits in the interior (n19=n30=112.33...), so these families cannot see it.
- `r39/gomory39.py`: Gomory-fractional style cuts taken from B^{-1} rows. It uses the HiGHS basis inverse that ships inside scipy 1.18 (`scipy.optimize._highspy._core`), so nothing was installed. Each candidate is re-derived by derive_cut and kept only if violated. On 177 it ran 5 rounds and found 48/30/54/7/20 cuts (max violation 0.89–0.97), then found no more. B&B on top of those cuts (sb, 20k cap) still capped: **177 is not closed**.
- Priority tries (sb, 20k cap): lnze, enzl and nlze all capped on 177 and on 63. HiGHS's own branching order can't be reused: the scipy wrapper does not expose the MIP tree.
- Certificates: still 179/191.

### 39.4 CG pair LP (labels c6,e,n4,n1): stalled, no bound (13:36 PST)
- Ran `r38/cg39.py` under prlimit 8 GB as the only big job, at about 1.2 GB. Setup: 182,513 profiles, 226 labels, 20,421 pricing groups. **3 profiles have an empty Y_p**: these are per-root pair kills, using the per-root Step 3/4 rows n4 and n1 for e=0 roots.
- Master objective by iteration: −0 (slack 1) for it 1–3, then −881.8, −180.8, …, −77.39 at it 12. It stayed at exactly −77.39 for it 12–18, with min reduced cost fixed at −6.693e4. That is several times BIG (1e4), so the symmetry-row duals sit at the big-M box: dual degeneracy. Each priced column opens new label-pair symmetry rows that only it touches.
- The restricted master has both missing columns (a restriction) and missing rows (a relaxation), so **−77.39 is not a bound in either direction**. No conclusion. I stopped the job (SIGTERM, my own process, pid 997562; log saved as r38/cg39_run1.log; no pkl written).
- Fix for next round: add all symmetry rows up front, one per label pair, about 25.6k equalities, rather than lazily. Add dual stabilisation (Wentges smoothing or a box step), and use a phase-1 with no big-M. Only then the exact c6≥1 SPLIT.
- **1299 stays OPEN.**

## Round 40

### 40.1 Brian's status bug (board c03248eb _14): fixed; the 3 pair kills are re-established with exact certificates (13:55 PST)
- **The bug.** `r38/cg39.py` local() returned "Y_p empty" for *any* non-optimal linprog status. Only status 2 means infeasible: 3 means unbounded (nonempty), and 1 and 4 are unknown. Fixed: status 2 counts as a kill; any other non-optimal status now raises "UNRESOLVED (not a kill)". cg40 inherits the fix.
- **Re-run (`r40/yp40.py`) on all 20,421 pricing groups:** 20,419 have status 0 and 2 have status 2. There were no other statuses, so nothing is unresolved. The 2 groups hold the same 3 profiles as in round 39: roster ids **17, 18, 216** (cp=e=0; types (5,5,5)×7, with n111=1, or n111=1, n222=1, (4,4,4)×1).
- **Exact Farkas ray.** It is found over the label set of the *whole* 276,472-profile roster (232 labels, no exclusions), so it does not depend on any upstream exclusion. The multipliers are 1·[Σy = 6], 3·[Σc6(L)y_L ≤ 2c6+Xhi] and 1·[−Σn1(L)y_L ≤ −D1].
  - Column check: 1 + 3c6(L) − n1(L) ≥ 0 for every label, i.e. a c6=0 profile has at most one m=1 vertex.
  - Right-hand side: 6 + 3·0 − 7 = −1 < 0. Here Xhi = 0 because every f is 0/1, and D1 = 7 counts the seven (5,5,5) vertices, each with 6−k = 1.
  - In words: the 6 neighbours would need 7 m=1 vertices in total, but Σc6(u) ≤ 0 forces every neighbour to c6 = 0, which has n1 ≤ 1.
- **`r40/verify_yp40.py`** (fractions only, stdlib, own re-derivation of labels and Xlo/Xhi/R/D4/D1 from the raw roster): **3/3 KILL-OK**. The certificates are in `r40/yp_kills40.json`.
- **N5 check (`r40/n5_check40.py`), with no 508 list and no margin filter:**
  - (a) Per-root lemma R10.2.3, re-derived. For all 35 N3 configurations with L3 ≤ 12, an N5 vertex forces L3 + Σc(6,m_i,w_i) ≥ **24 > 12**, subject to Σ(w−m) ≤ 4cp2+6cp3−λ2. So **N5(v) = ∅ at every root**. This also confirms c(k,m,w) ≥ 0 for all types.
  - (b) Bookkeeping over the full roster: all 276,472 profiles, including 228,915 with e=0, have |N5| = 0 and Σm = 750−6C3−2e.
  - Per Brian, the Step 3/4 rows need only e(v)=0 and N5(v)=∅, not N5(u_i)=∅. (a) gives N5 at every vertex anyway.
- **CG cuts (step 4).** `verify37.indep_ub` now re-derives every variable bound from p and the class list: n ≤ type count; e ≤ min over ends of (6−m)·count; z ≤ 1; l ≤ cp2+2cp3+e, which is the one trusted model fact. A profile FAILs if the model's ub list disagrees. The cuts and the B&B both use these independent bounds. Cut certs ip 0/1 re-verify OK, and the tamper test is still rejected. A full re-verify of the 179 certs is running (verify_r40.log).

### 40.2 IP certificates: 177 closed by k=2-orbit decomposition + branch sorting + root CG cuts → 180/191 (14:15 PST)
- **New symmetry modes** in `vmodel37` (carried through the prover and the verifier):
  - **'g' (branch sorting).** Let H be the stabiliser of the anchors in S6. Every row is label-free, so H acts on the feasible points. With g_i = Σ_{non-free c ∋ i} f_c(i)·n_c, we may assume g is sorted inside each H-block: one block [0..5] when cp2=0, and blocks [0,1] and [2..5] when cp2=1. This replaces the round-38 a_q rows; it is not combined with them.
  - **'g1' (decomposition by the k=2 pair vector, when n2 = 1, n222 included).** The single k=2 vertex has a support q. H maps q to one orbit representative: (0,1) when cp2=0, and (0,1), (0,2), (2,3) when cp2=1. That gives one subproblem per representative q0, with z[q0,1]=1, and g sorted inside the blocks of Stab_H(q0). Those stabilisers are Sym{0,1}×Sym{2..5} (48), Sym{3,4,5} (6) and Sym{0,1}×Sym{2,3}×Sym{4,5} (8); orbits and stabiliser sizes were checked by brute force. The verifier demands a tree for every (anchor rep, q0) pair.
- **177** (cp2=1, n2=1): with g1 and 8 rounds of root Gomory/CG cuts (148, 78 and 48 cuts), **each of the 3 subproblems is infeasible at the root (1 node each)**. Without cuts, g1 hit the 20k cap. `verify37` (independent ub, exact cut re-derivation): **177 OK**. The cert is `r40/certs/ip_177.json.gz` (SHA256SUMS).
- The cuts_run job (old sb plus cuts, 60k cap) failed on 63, and also on 98 and 169 at the time of this entry (see log). g+cuts on the rest is running (`/var/tmp/e934/r40/sbgc.log`).
- **IP certificates: 180/191.** Open: 63, 74, 75, 98, 99, 169, 170, 171, 173, 187, 188.

### 40.3 Status at 14:30 PST
- **IP certificates: 182/191**, all verified by verify37 with independent bounds:
  - **169**: old sb + root cuts, from cuts_run, 127 nodes.
  - **177**: g1 + cuts.
  - **188**: g + cuts, infeasible at the root.
  - Open: 63, 74, 75, 98, 99, 170, 171, 173, 187.
  - Failed attempts: cuts_run failed 63 and 98 at the 60k cap; g + cuts failed 187 at 20k. The g + cuts job continues on the rest (`/var/tmp/e934/r40/sbgc.log`); cuts_run continues.
- **(A) Column generation, no closure yet.**
  - `cg40`: phase-1 Farkas pricing works. The restricted master became feasible with no artificials after 6 iterations (12k columns).
  - Phase 2 with exact duals: UB(u) is 1e6–6e8, so the dual degeneracy is confirmed. Wentges smoothing with center = the first exact duals does not help.
  - `cg41` (box step, |u−uc| ≤ 20 on the duality and symmetry rows, box columns in the primal) is running as the one big job, about 1.5 GB under the 8 GB cap. **Best true Lagrangian bound so far: UB = 277.72.** This is valid for any dual vector, but it is still weak (round 38's coarser pair LP had optimum +88.76).
  - The exact c6≥1 split and the refined-margin re-solve wait on a converged master. **No LP closure claimed.**
- **1299: OPEN.**

## Round 41

### 41.0 Board peer review (thread c03248eb, read via the board CLI)
- Brian (_14) and Cleveland (_15) found the root CG cut rule sound: "floor rule sound even for negative coefficients since x≥0; ... sequential derived rows valid by induction". Cleveland adds that every bound must be a genuine model bound. This is covered by `indep_ub` (40.1); the only trusted bound is l ≤ cp2+2cp3+e.
- Both accept the per-root lower rows (S3/D4/D1) using only e(v)=0 and N5(v)=∅ over the full pre-margin roster; N5(u_i)=∅ is not needed. Brian's argument: the 6−k_v(x) missed branches, each z forced into B_i, m_{u_i}(x) = 6−m_v(x). This, 40.1's N5 check and the exact Farkas rays cover the review items.
- The round 40 symmetry steps (g / g1) were posted at _18. **No review of them yet.**

### 41.1 The pair LP as one compact LP (`r41/lp41.py`)
- I aggregated the neighbour vectors y over **groups**: same label plus identical local-row data. The local rows are homogeneous and identical within a group, so this is an **exact reformulation** (split back proportionally), not a relaxation. It gives a true LP optimum with no column generation.
- (c6,e) labels: 14 labels, 713 groups, 192k columns. Solved in 6 s with HiGHS IPM: **max Σπ·Mub = +87.52**. The round 38 per-profile pair LP gave +88.76; the difference comes from the refined Mub values now in r38_mub.pkl. Support: 96127 (line 1, Mub 122.7), 276254 (cp2=2, Mub 176.3), 172976, 275707, 172070, 132466.
- Incremental refinements are running in sequence as the one big job under the 8 GB cap: n4 (131 labels, 14,405 groups, 2.07M columns, 10.6M nnz), then n1, then n4+n1.

### 41.2 IP certificates by support-vector orbit decomposition: **185/191** (14:58 PST)
- **Mode 'gb' (new).** Subproblems are indexed by the vector b = (b_T) of support counts of the NON-FREE k=3 vertices, one entry per 3-subset T (20 of them). `bvec_reps` visits every vector with the right total, generates its full H-orbit and keeps the orbit minimum, so the subproblems cover every root. Each subproblem fixes Σ_{non-free k=3 classes with S=T} n = b_T, then sorts g inside the point orbits of Stab_H(b0), but only when that stabiliser is the full product of symmetric groups on those orbits (checked by order). The verifier recomputes the representatives itself.
- **Mode 'ga' (new).** The same construction over the full k=2 pair vector a = (a_q), fixing z[q,a_q]=1. Rep counts: n2=5/cp2=0: 52; n2=7/cp2=0: 313; n2=5/cp2=1: 415; n2=6/cp2=1: 1201.
- **New certificates, all verify37 OK** (independent bounds, exact cuts):
  - 171: gb, 16 subproblems, all root-infeasible.
  - 170: gb, 69 subproblems, 205 leaves.
  - 187: gb, 1204 subproblems, all root-infeasible.
- 173: gb solved 15/16 subproblems; one hit the 20k cap. Rerun at 60k with 8 cut rounds.
- ga on 63 stalled on its first subproblem (stopped, SIGTERM, my process). The g+cuts batch was stopped too (SIGTERM, my process): it had added nothing beyond 188.
- **Open: 63, 74, 75, 98, 99, 173.** gb is running on 98/99/63, ga on 74/75.

### 41.3 Which refinement moves the LP bound? None of them (15:10 PST)
- These are exact optima of the compact grouped pair LP (`r41/lp41.py`, HiGHS IPM, 8 GB cap):

| labels | nL | groups | columns | max Σπ·Mub |
|---|---|---|---|---|
| (c6,e) | 14 | 713 | 192k | **+87.5152** |
| (c6,e,n4) | 131 | 14,405 | 2.07M | **+87.5152** (455 s) |
| (c6,e,n1) | 32 | 4,948 | 341k | **+87.5152** (29 s) |
| (c6,e,n4,n1) | 226 | 20,421 | 4.80M, 25.4M nnz | **did not fit in 8 GB**: the process died at the address-space cap, with no system OOM; I did not raise the cap |
| (c6,e) + exact labels for the 4 c6≥1 support profiles (276254, 172976, 275707, 172070) | 18 | 717 | — | **+87.5152** |

- **Conclusion:** at this optimum no neighbour-label refinement binds. The n4/n1 Step 3/4 rows and the exact split of the c6≥1 support leave the bound unchanged to 4 decimals. The full (c6,e,n4,n1) LP is at most each of these, but the refinements give no sign it would move.
- **What-if exclusions (exploratory only, not proofs):**
  - Without 276254 (cp2=2, Mub 176.3): +81.79.
  - Without 96127 (line 1, Mub 122.7): +74.61.
  - Without both: +67.49. Next in the support: 90036 (Mub 104.0), 275989 (Mub 113.0), 55721 (Mub 162.3).
- So the LP route needs either sharper per-root margins (Mub) over a broad family, or new non-label global rows. Killing a few support profiles only shifts the mass. **No LP closure; 1299 OPEN.**
- **IP:** 185/191.
  - 98 under gb: 7 of 122 subproblems solved before the 8th hit the cap. The prover stops at the first failure; next round it should keep going and certify per subproblem.
  - Running: gb on 99 then 63; gb at 60k with 8 cut rounds on 173; ga on 74 then 75 (313 subproblems each); and the old cuts_run.

## Round 42

### 42.1 Per-subproblem certification (CONT mode) (15:15 PST)
- `prove37.py` with `CONT=1` keeps going after a subproblem fails. It writes `ip_XXX.partial.json.gz` (the certified subtrees plus the failed keys), resumes from it, and writes the final cert only when every subproblem is certified. The verifier is unchanged and needs the full key set.
- I stopped (SIGTERM, my processes) the old cuts_run (about 90 min, redundant), the r41 gb/ga loops and the 60k rerun of 173. They restart in CONT mode: gb with 6 cut rounds on 173, 98, 99, 63; ga with 4 on 74, 75.

### 42.2 Per-root margin sharpening moves the LP: +87.52 → +70.04 with two profiles
- `r42/sharpen42.py` uses the same per-root stage-2 model as refine38 (stage2f, β = 15), now on positive-Mub survivors. If stage2f kills with lhs replaced by lhs − t, then M(v) < t at every root with that profile, so Mub = t. I take the smallest integer t by bisection; a timeout counts as "not killed", which can only weaken the bound. It also checks that the stage-1 survivor order matches.
- **96127 (line 1): Mub 122.75 → 36. 90036: 104.03 → 31.** No change for 276254 (176.29) or 275989 (113.01): stage2f does not kill even at lhs − M1. 55721 is still running.
- Compact (c6,e) pair LP with the two sharpened values: **+87.5152 → +70.0423**. New support: 276254 (Mub 176.3, 0.29), 172070 (0, 0.29), 90369 (86.7, 0.22), 248309 (−0.1), 132466 (−20.9).
- Next: `r42/loop42.sh`, which alternates (solve LP → sharpen the positive-Mub support) until the support is exhausted.

### 42.3 Sharpen/solve loop converges at +63.95; 276254 is the obstruction (15:20 PST)
- I stopped the 55721 sharpening run (SIGTERM, my process) after about 20 min and started `loop42.sh` (TL 60 per stage2f call). 55721 never came back into the support.
- Trajectory of the (c6,e) compact pair LP with sharpened Mub:

| it | max Σπ·Mub | sharpened this step |
|---|---|---|
| 0 | +87.5152 | — |
| 1 | +70.0423 | 90369: 86.68 → 27 |
| 2 | +65.3121 | 71638: 96.11 → 53 |
| 3 | +64.6429 | 72334: 90.28 → 20 |
| 4 | **+63.9514** | support_mupos = {276254} only, already tried → loop stops |

- At the fixed point the only positive-Mub support is **276254** (cp2=2; types (3,2,3,1)×5, (3,2,4,2), (3,3,4,1); weight 0.4167, Mub 176.3). The other support has Mub ≤ 0: 98412 (−13.8), 168545 (−29.4), 172070 (0.0).
- 276254 is also **integer-feasible in the per-root IP** (vmodel37, CUTS=4). Anchor reps ((0,1),(0,1)) and ((0,1),(0,2)) have integer points, so no per-root certificate exists for it in the current model. Only ((0,1),(2,3)) is infeasible.
- What-if without 276254 (exploratory only): **+53.13**. Next support: 275989 (Mub 113.0), 72663 (80.8).
- Running: a retry of 276254, 275989 and 72663 with TL 400 (`RETRY=1`, keeps the min).
- Conclusion: per-root sharpening has run out for 276254. Any further progress on the LP route needs a genuinely new global row that limits the cp2=2 / c6=2 roots of this type, or new per-root structure (a model extension) that kills 276254's anchor reps (0,1),(0,1) and (0,1),(0,2). **1299 OPEN.**
- IP (CONT):
  - 74 under ga: 312/313 certified; only a0 = (0,…,0,7) fails, with all 7 pair-vertices on one pair, i.e. the largest stabiliser. Retrying it at cap 150k with 10 cut rounds of 120 after 75.
  - 173 under gb: 14/16; the failures are b0 = e3·2 and e2+e3 (anchor (0,1)).
  - 98 under gb: running (122 subproblems).

### 42.4 IP cert 75; the cp2=2 family is the LP obstruction (15:30 PST)
- **IP 75 CERT** (ga, 313/313 subproblems, 316 leaves). It finished in the r41 ga run at 15:01 just before that loop was stopped. Independently verified by `verify37.check_profile`: ok, 316 leaves, 0 empty. Copied to `r40/certs/ip_075.json.gz`, and SHA256SUMS was updated and re-checked. **IP certificates: 186/191. Open: 63, 74, 98, 99, 173.**
- Longer TL retry (400 s): 276254 and 275989 still unsharpenable (stage2f does not kill even at lhs − M1). **72663: 80.77 → 51.**
- What-if chain at the current Mub (exploratory only, not proofs): full **+63.95** → without 276254, **+50.65** (support 275989 Mub 113, 72807 Mub 67.6) → also without 275989, **+47.50** (support 72807 67.6, 55721 162.3, 276209 125.0).
- **Pattern:** the hard positive-Mub profiles 276254, 275989 and 276209 are all **cp2=2, cp3=0, e=0, n111=n222=0, built almost entirely from (3,2,3,1) types**. stage2f cannot sharpen them, and 276254 is integer-feasible in the per-root IP. A new valid global row bounding the density of such cp2=2 roots (or of their (3,2,3,1) incidences) is the natural next target. Label refinements (41.x) and per-root sharpening (42.2–42.3) are exhausted on this family.
- Queued: 74's last subproblem (ga, cap 150k, 10×120 cuts), then 173's two failed gb subproblems at the same cap; gb on 98 → 99 → 63 is still running (cap 20k).

## Round 43

### 43.1 Neighbour-budget rows R9/R10 (paper proof) (15:50 PST)
Setting: a root v of a 6-regular girth-6 G at n = 433; branches i = 0..5 with neighbours u_i. For y ∈ N3(v), p(y) is the number of parents in N2(v) and A(y) is the set of their branches; y has at most one parent per branch, since two would close a C4 through u_i. For x ∈ N4(v), f_x(i) is the number of geodesics v–u_i–z–y–x.

**Roster premise (P).** Every vertex u of G is itself a root with a roster profile, so cp2(u) ≤ 2, cp3(u) ≤ 1, never both (L3 ≤ δ = 12; the same guards vmodel37 asserts). Hence P(u) := Σ_{w ∈ N3(u)} (p_u(w) − 1) = cp2(u) + 2cp3(u) ≤ 2.

**Lemma 43.1 (R9).** For every branch i:
N_i := Σ_{y ∈ N3(v): i ∈ A(y)} (p(y) − 1) + Σ_{x ∈ N4(v)} (f_x(i) − 1)^+ ≤ P(u_i) ≤ 2.

*Proof.* All distances are from u_i.
- (a) Let y be a p ≥ 2 vertex of v with i ∈ A(y), and let z_i be its parent in branch i. For each other branch j ∈ A(y), the parent z_j ∈ B_j is at distance 3 from u_i via u_i–v–u_j–z_j; it is not closer, by girth 6. Its parents in N2(u_i) include u_j (through v) and y (through z_i). Each such y adds a distinct parent to z_j beyond the base parent u_j. In total y adds p(y) − 1 extra parent incidences, spread over the z_j.
- (b) Let x ∈ N4(v) with f_x(i) ≥ 1. Then d(u_i,x) = 3: it is at least 3 because d(v,x) = 4, and at most 3 because of the path. The f_x(i) geodesics through u_i end in distinct neighbours y of x, one parent per branch, and each such y lies in N2(u_i). So p_{u_i}(x) ≥ f_x(i), and x adds at least f_x(i) − 1.
- The vertices in (a) lie in N2(v) and those in (b) in N4(v), so they are distinct, and the incidences are distinct parent edges. Hence N_i ≤ P(u_i). Lateral edges only add parents, so ignoring them keeps the bound valid. ∎

**R9 as a model row (vmodel37, opt-in `R43=1`).** For each i: #{anchors a : i ∈ A_a} + Σ_c (f_c(i) − 1)^+ n_c ≤ 2. cp3 anchors are not modelled, so their term (2 per branch of the triple) is dropped, which keeps the row valid.

**R10 (anchor f-floor, cp3 = 0).** A class anchored at a set `an` is adjacent to y_a for each a ∈ an. Each y_a contributes one geodesic on each branch of A_a. So f ≥ Σ_{a ∈ an} 1_{A_a} componentwise, and classes violating this are set to n_c = 0. (The old rule only asked A_a ⊆ S.)

**Corollary 43.2 (paper; kills 276254 and 276209 in every anchor case).** Let v have cp2 = 2 and a mode-2 N4 vertex x\*, i.e. a vertex adjacent to both p=2 vertices; with cp3 = 0, w − m = 2 forces m-neighbours y1 and y2.
- If A1 ∩ A2 ∋ i, then N_i ≥ 1 + 1 + (f_{x\*}(i) − 1) = 3 > 2, since f_{x\*}(i) ≥ 2 by R10.
- So A1 ∩ A2 = ∅ and k(x\*) = |A1 ∪ A2| = 4.
- Hence a cp2 = 2 root has no mode-2 vertex of type (3,·,·,2). This kills 276254, whose (3,2,4,2) needs |A1 ∪ A2| = 3, and 276209, which has the same (3,2,4,2).
- Round 42's IP case split agrees: (01,23) was already infeasible, and (01,01) and (01,02) are now root-infeasible in one node each.
- This answers 43 task (2): the anchor split ends with all 3 cases killed, so no per-case Mub is needed. stage2f is anchor-blind anyway.

**Empirical check (r43/check_r9.py, real graphs).** On every (v, i) of the PG(2,5) incidence graph (62 vertices, 6-regular, girth 6) and of 8 random girth ≥ 6 graphs with max degree 6 (n = 120–433), the script recomputes:
- the R10 identity f_x(i) = Σ_{y ∈ N(x) ∩ N3} [i ∈ A(y)], checked against direct path counts;
- the inequality N_i ≤ P(u_i).

Result: 12,652 (v, i) tests, **0 violations**. Equality holds in all 372 tests of PG(2,5), and in 456 random tests. Only the graph inequality is tested; premise (P) is the roster fact and does not hold in these non-extremal graphs.

### 43.2 R9/R10 per-root kills move the pair LP +63.95 → +36.58; IP 63, 74, 98, 99 certified (15:55 PST)
- `r43/loop43.py` alternates two steps. First it solves the compact (c6,e) LP with the sharpened Mub, excluding every per-root kill so far (`KILLFILE`). Then it runs the per-root IP with R9/R10 (`R43=1`, no cuts, cap 3000) on each support profile not yet tested.
- Trajectory: 63.95, 50.65, 48.97, 43.25, 41.34, 40.34, 39.46, 39.02, 37.51, …, **36.58** after 19 iterations. That is 53 support profiles killed, plus 276209 (Cor. 43.2).
- **Every one of these 54 kills has an R43 certificate**: `r43/certs/roster_<id>.json.gz`, checked by `r43/verify43.py`, which is solver-free (exact fractions, verify37 with R9/R10). **59/59 certificates OK.**
- Final support: 97514 (Mub 0, weight 0.52; IP capped at 3000), **275989** (cp2=2, (3,2,3,1)×6 + (3,3,4,1)×2, Mub 113.0, weight 0.35) and 132466 (e=6, Mub −20.9).
- 275989 is **IP-feasible even with R9/R10/R12** (R12 is in 43.3) in all three anchor cases. For example, in case (01,01) each anchor carries three (3,2,3,1) of type f = (1,1,1) on {0,1,2} and one (3,3,4,1) of type f = (1,1,2). It is now the **only** positive-Mub profile in the support. What-if without it (exploratory): +33.82.
- The summed form of R9 as an LP row (Σ_L P(L) y ≥ (2cp2 + 6cp3 + Σ n(w−k)) Λ, `NB43=1`) does not move the bound (36.5781 both ways). As expected, it only differs from the c6 window on c6 = 3 labels.
- **IP certificates with R9/R10** (`R43=1`; flagged `r43: true` in the certificate; `verify37` turns the rows on only for such certificates):
  - 63: 13 leaves, after 2 cut rounds.
  - 98: 117 leaves.
  - 99: 29 leaves.
  - **74**: ga, 313/313 subproblems, 313 leaves, 19 s.
  - All verified.
  - Negative control: the certificates for 63, 98 and 99 **fail** when R9/R10 are switched off ("invalid cut").
  - **173**: gb, 15/16 subproblems at cap 20k; b0 = 2·e3 is retrying at cap 150k with 10 × 120 cuts.
- **IP total: 190/191 with R9/R10, pending peer review of Lemma 43.1; 186/191 without.** The R43-free runs keep going: old ga 74 at cap 150k, gb 98 → 99 → 63, then 173 at cap 150k.

### 43.3 Budget at an anchor vertex (R12), proof and check
**Lemma 43.3.** Let y be a p=2 vertex of v with A(y) = {b,c}, and let X(y) = N(y) ∩ N4(v). Then
P(y) ≥ 1 + Σ_{x ∈ X(y)} Σ_{t ∈ A(y)} (f_x(t) − 1), and P(y) ≤ 2 by (P).

*Proof.* All distances are from y.
- v ∈ N3(y), and its parents u_b and u_c lie in N2(y). This contributes 1.
- For x ∈ X(y) and t ∈ A(y): x has f_x(t) − 1 neighbours y'' ∈ N3(v) other than y with a parent z'' ∈ B_t.
  - z'' is not y's own parent in B_t, else z''–y–x–y'' is a C4.
  - d(y, z'') = 3: there is the path y–z_t–u_t–z''. Distance 2 is impossible: N2(v) is independent, and z'' and x are in different layers.
  - y'' ∈ N2(y) through x. A lateral edge y~y'' would close a triangle with x.
  - So y'' is an extra parent of z'' at y, beyond u_t.
- Distinct (x, y'') pairs give distinct y'': if y'' were adjacent to two vertices of X(y), that would close a C4 through y.
- So the extra incidences are distinct. ∎

Model row (`R43=1`): for each anchor a, Σ_{c : a ∈ an(c)} n_c Σ_{t ∈ A_a} (f_c(t) − 1) ≤ 1. It is appended after R9/R10, so older R43 certificates keep their row indices.

Empirical check (`r43/check_r9.py`): for every p ≥ 2 vertex y of every root, with the general form (p(y) − 1) + Σ_x Σ_{t ∈ A(y)} (f_x(t) − 1) ≤ P(y), over the same 9 graphs: 49,986 tests, 0 violations. R12 does not kill 275989.

### 43.4 Board _23–_32 folded in: type exclusions, h-split, the A_h row (16:00 PST)
- **Board.** Replies after _22: Cleveland _23/_24 (the 276254 motif: two p=2 vertices with a common N4 neighbour must have disjoint branch pairs), the _25/_27/_28/_31/_32 posts on the thread, Peter _26 (transpose (3,2,4) → (2,3,4) pointwise), and Cleveland _29/_30 (a global A_h row and local neighbour rows, stress-tested on 2,237 fixtures).
  - _28's "branchwise antipode budget" is exactly Lemma 43.1 (R9), derived independently here.
  - _23/_24 is Cor. 43.2.
- **Type exclusions (`r43/typex43.py`).** Apply Lemma 43.1 to one N4 vertex x and its own parents only. That is a necessary condition, and the roster cap at v allows at most two p=2 parents, or one p=3 and no p=2. Enumerating all parent configurations shows which (k,m,w) are impossible at every root:
  - impossible directly: (2,1,3), (2,4,5), (2,5,6), (3,2,4), (3,3,5);
  - impossible because their transpose is (Lemma 24.1 pointwise, as in Peter _26): (2,3,4), (2,5,5), (2,6,6), (3,5,6), (3,6,6), (3,6,7), (4,6,7).
  - Of these, (2,3,4) is new for the LP: its transpose (3,2,4) occurs in 17 profiles. The others' transposes never occur, so duality already zeroed them.
  - This excludes 77,864 of the 276,472 roster profiles; 6,246 of them were still in the pair LP (6,288 columns after the h-split).
  - Note: (2,1,3,2) cannot exist even by girth: one parent with w = 3 needs p = 3, hence k = 3. The roster generator is looser than the graph here, which is harmless.
- **h-split (`r43/hsplit43.py`, `verify_h43.py`).** For each of the 386 cp2=2 profiles left in the LP, I ran the per-root IP (R43 v2 = R9/R10/R12) at each anchor rep: (01,01) is h=2, (01,02) is h=1, (01,23) is h=0. An h is dropped only on an IP infeasibility tree, and every tree is re-checked solver-free.
  - **355 of the 386 are killed in all three h.** 7 keep only h=0, 1 only h=2, 1 keeps {1,2}, and 22 keep all three.
  - Verified: 386 profiles, 0 errors.
- **LP (`HSPLIT=1`).** cp2=2 columns are split by h, and labels carry h. Rows from _29/_30, re-derived in _32 and checked again here:
  - cp2=2 with overlap h: Σ_{c6(L) ≥ 1} y ≥ (4−h)Λ and Σ_{c6(L) ≥ 2} y ≥ hΛ;
  - cp3=1: Σ_{c6=2, h=2} y ≥ 3Λ;
  - cp2=1: Σ_{c6 ≥ 1} y ≥ 2Λ;
  - global: 3B ≤ A2 ≤ 3B + A1/2.
  - My check of the global row: two distinct 6-cycles meet in a path of length 0–3; a disconnected meet would need p ≥ 4. A shared 3-path makes a theta, with 2 cp3 endpoints and 6 interior h=2 roots. Every cp2=2 root lies on exactly its two cycles. A shared-path endpoint with c6 = 3 would put the pair inside a theta. So A1 = 2(P1+P2) and A2 = P2 + 3B.
- **Bound.** Inputs: TYPEX, HSPLIT, the killfile (159 per-root kills; the uncertified ones are being certified now, see 43.5), and the sharpened Mub. Result: **max Σπ·Mub = +36.5781, unchanged.**
  - Support: 97515 (c6=0, (2,3,3)×4, Mub 0), **275989 at h=1** (weight 0.348, Mub 113.0) and 132466 (e=6, Mub −20.9).
  - Before 97514 was killed, 275989 split into h=1 (0.232) and h=2 (0.116), and the A2 ≤ A1/2 row was tight.
- **Remaining obstruction: 275989 at h = 1** (anchors (01,02)). It is IP-feasible with R9/R10/R12, and stage2f cannot sharpen it. In the IP point, each anchor carries three (3,2,3,1) with f = (1,1,1) and one (3,3,4,1) with f = (1,1,2) on a fresh branch.

### 43.5 Certificates, IP status, what-if (16:10 PST)
- **All 159 per-root kills in the killfile used for the +36.58 bound are certified.** `r43/verify43.py certs killfile43.json`: **VERIFIED 163, FAILED 0, killed-without-cert 0** (159 roster certificates plus the IP certificates 63, 74, 98, 99). The 355 all-h cp2=2 kills are verified by `verify_h43.py`. The type exclusions are the paper argument in 43.4 together with `typex43.py`.
- **Row versions.** R43 = 1 means R9/R10; R43 = 2 adds R12. Certificates store the version (`True` is read as 1).
  - The first 173 run mixed v1 and v2 trees. Its cuts are indexed after the model rows, so the extra R12 row shifted them, and the verifier correctly rejected the certificate ("leaf fails").
  - I renamed that file to `ip_173.mixed_v1v2_INVALID.json.gz.bak` (not deleted) and am re-running all 16 subproblems of 173 under v2 at cap 150k with 10 × 120 cuts.
  - The cp2=0 certificates (63, 74, 98, 99 and the roster cp2=0 kills) have no R12 rows, so v1 and v2 coincide for them.
- **IP status: 190/191 with R43** (63, 74, 98, 99 new; 173 re-running under v2). **186/191 without R43.** The R43-free runs continue: gb 98 reached 120/122, and gb 99 (410 subproblems) is running.
- **What-if without 275989** (exploratory, not a proof; no TYPEX or h-split; 30-iteration cap; kills after the snapshot not yet certified): 33.82 → … → **+21.23**. The support moves to cp2=0/1 profiles, e.g. 71638 (Mub 53) and 165562, plus 275965 (cp2=2).

## Round 44 (from 16:12 PST): the 275989 (h=1) obstruction, R13, IP 173

### 44.1 Shared-path structure and exact neighbour c6 (proved)
- **Lemma 44.1.** Let v be a cp2=2 root, with 6-cycles C1, C2 (antipodes y1, y2). Then C1 ∩ C2 is a path of length ℓ ∈ {0,1,2,3}. A disconnected intersection would give some vertex p ≥ 3 on a cp2 root, or a cycle of length ≤ 5. ℓ = 3 is a theta (both endpoints cp3).
  - The ends of the shared path have h=1, and interior vertices have h=2. ℓ=0 means h=0.
  - ℓ(v) = 2 iff y1 and y2 share their parent in the common branch.
  - Hence A1 = 2(P1+P2) and A2 = P2 + 3B, where P_ℓ is the number of cycle pairs meeting in an ℓ-path. These are the _29/_32 global rows.
- **Lemma 44.2 (exact neighbour c6, e(v)=0).** c6(u_i) = cyc_v(i) + Σ_x C(f_x(i),2) + s_i.
  - A 6-cycle through u_i that avoids v has the form u_i–z–a–b–c–z′, with z, z′ ∈ B_i and a, c ∈ N3(v).
  - If b ∈ N4, b is an x with two geodesics through u_i. If b ∈ N2, a and c are two p=2 vertices on the same branch pair sharing their other parent. That is only possible when h=2, with at most one such branch, so s_i ∈ {0,1} and Σ s_i ≤ 1.
- `r44/c6split44.py` (HiGHS MILP on vmodel37 with R43 v2; exploratory) lists the feasible neighbour-c6 multisets (#c6 = 0,1,2,3) for 275989:
  - h=2: (2,2,1,1), (2,2,2,0), (3,0,2,1), (3,0,3,0);
  - h=1: (1,4,1,0), (2,2,2,0), (3,0,3,0);
  - h=0: (0,6,0,0), (1,4,1,0), (2,2,2,0).
- **SP44 rows (lp41 `SP44=1`).**
  - An h=1 root has a c6=2 neighbour with h ∈ {1,2} (its shared-path neighbour).
  - An h=2 root has #nb(c6=2, h=1) + 2·#nb(c6=3) ≥ 2.
  - Both are valid but leave the bound unchanged (+36.5781).

### 44.2 R13: the _39 x–w–b–t family, as R43 version 3 (proved; graph-checked; no kill)
- **Statement.** Fix x ∈ N4(v). Let S = N(x) ∩ N3(v) and Z = N(S) ∩ N2(v), so |Z ∩ B_i| = f_x(i), with distinct owners by C4. Let F_i(x) = Σ_{w ∈ N(x)∩N4(v)} f_w(i).
- **Proof.** The paths x–w–b–t, with b ∈ N(w) ∩ N3 and t ∈ N(b) ∩ B_i, are simple and pairwise distinct.
  - t ∉ Z, since otherwise x–a–t–b–w–x is a 5-cycle (b ≠ a by the triangle).
  - So t is at distance exactly 3 from x, and t is distinct from the u_i targets of the f-collisions.
  - In branch i at most 5 − f_x(i) targets are available, so the family gives ≥ (F_i + f_x(i) − 5)^+ extra parents.
  - Together: **Σ_i (f_x(i)−1)^+ + Σ_i (F_i(x)+f_x(i)−5)^+ ≤ P(x) ≤ 2.**
- **Class level.** Summing over the class by convexity, with auxiliaries g_{c,i} ≥ 0:
  - g_{c,i} ≥ Σ_{c′} e[c,c′] f_{c′}(i) + n_c (f_c(i) − 5), with loops counted twice;
  - Σ_i g_{c,i} ≤ (2 − Σ_i (f_c(i)−1)^+) n_c.
  - Implemented as `R43=3` in vmodel37: the g keys are appended after z, and the rows are appended last, so v1/v2 certificates are unchanged.
  - verify37.indep_ub re-derives g ≤ 2·count, and the verifier accepts r43 ∈ {1,2,3}.
  - prove37 branches on g last (PRIO).
- **Graph check (`r43/check_r9.py`).** PG(2,5) incidence plus 6 random girth-6 graphs (n = 120–433): **R13 0 violations in 178,812 tests**; R9 and R12 also have 0. PG(2,5) has diameter 3, so it has no N4 and gives no R13 tests.
- **On 275989: no kill.** `t43.py 275989` with R43=3 is integer-feasible at all three h, as predicted in _39: its N4 neighbours are (3,3,3,0).
- **Brian's _36 corridor family x–a–w–y (y ∈ N3 \ S)** needs vertex-level N3–N4 incidence, i.e. which y a given w touches. The class model only has N4–N4 class edges e[c,c′] and the f vectors, so that family cannot be written without a type refinement, which is not done.
- **Peter _34/_35.** The p(y)−1 strengthening of 43.3 coincides with R12 for p=2 anchors, which covers every anchor vmodel models.
  - For a p=3 vertex it says every N4 neighbour x of y has f_x(t) ≤ 1 on all three t ∈ A(y).
  - vmodel37 has no cp3 anchor variables (cl[4] indexes cp2 anchors only), so this needs a cp3 anchor model. Not done; it does not touch 275989 (cp3=0).
  - check_r9 already tests the p(y)−1 form, with 0 violations.

### 44.3 IP 173: single-version certificate
- The 173 rerun under R43 v2 (gb, CUTS=4, cap 20k, CONT) finished: **16/16 subproblems certified**.
- `verify37.check_profile` (exact, independent bounds; r43=2 from the cert): **ok, 16 leaves, 0 empty**. The profile equals profiles37.json ip[173].
- Copied to `r43/certs/ip_173.json.gz` and SHA256SUMS updated (`sha256sum -c` OK).
- **IP certificates: 191/191 with R43** (v1 or v2 per certificate) and 186/191 without. The no-new-rows runs (ga 150k; gb 98/99/63 chain) continue.

### 44.4 What the LP optimum is: a self-consistent "ℓ=1 world" (analysis; no kill)
- Inputs: HSPLIT + TYPEX + the 159 certified kills + MUBPOS. Result: **+36.5781** (`r41_lp_r44a.pkl`, which now stores the full y).
- The neighbour distributions at the optimum:
  - 275989-h1 (0.348): 3 neighbours with c6=0 and 3 neighbours labelled (c6=2, h=1), i.e. config (3,0,3,0);
  - 97515 (c6=0, X=4): 2 neighbours that are 275989-h1;
  - 132466 (e=6).
- **There is no h=0, h=2 or cp3 column.** So every vertex on a 6-cycle is a 275989-h1 root, A2 = B = 0, and every pair of meeting hexagons shares exactly one edge (ℓ=1).
  - Each hexagon is then perfectly matched by its 3 shared edges, and the hexagon-adjacency graph is 3-regular. Pure cycle counting (A_h rows) cannot refute this.
- **Forced local pattern (proved in that world).** Take the anchors y1 (A={0,1}), y2 (A={0,2}); z_b is y_b's parent in branch b.
  - u_1 has c6=2. Its second cycle D is a doubling cycle u_1–z–a–x–c–z′ of a (3,3,4,1) vertex x with f_x(1)=2. s=0 at h=1, and the (3,2,3,1) have f ≤ 1.
  - D must contain the shared edge u_1–z1 and must not contain y1, since otherwise C1 ∩ D ⊇ u_1–z1–y1 gives ℓ=2.
  - So x is not the (3,3,4,1) attached to y1, because its branch-1 neighbours include y1. Hence **x is the (3,3,4,1) attached to y2, its fresh branch is 1, and one of its p=1 branch-1 neighbours is a child of z1 other than y1.** Symmetrically at u_2. This is the "cross" pattern.
  - The pattern is self-similar. From u_1's view the anchors are z0 (A = {v, z1}) and x2 (A = {z1, z″}). The doubling on the v-branch is y2, which is attached to x2 and has a branch-v neighbour z0′, a child of u_0, the anchor z0's v-branch parent. That is exactly the cross pattern again.
  - The budgets at z1, x2 and y* (43.1/43.3/R13-type collision counts) give no extra collision at radius ≤ 3. Each anchor y1 lies on a second hexagon E through its common-branch parent z0, E = z0–y1–a–b–c–d with a, c ∈ N4 and d a p=1 child of z0. That is also locally consistent.
- **Consequence.** Killing 275989-h1 needs information the current model does not carry:
  - z-identity (which p=1 N3 vertices share a parent with an anchor; this is Brian's N2-owner data);
  - or an ℓ label on h=1 columns (ℓ=1/ℓ=2) together with radius ≥ 4 facts;
  - or a non-local argument.
- In the cross pattern every doubled branch is on-cycle (u_1, u_2 are on C1, C2). So the on-C6 edge flag proposed in _40 does not separate the optimum: all three c6=2 neighbours sit on on-C6 edges.
- **Bound unchanged: +36.58, with 275989 (h=1) the only positive-Mub support. 1299 OPEN.**
- **Per-root check (`r44/cross44.py`, HiGHS MILP on vmodel37 R43 v2, exploratory).** For 275989 at h=1 I forced each anchor's private branch to be doubled by a class anchored at the other anchor (CROSS), at its own anchor (SAME, giving ℓ=2 at u_1 and u_2), or one of each (MIX). **All three are FEASIBLE.** So the cross pattern is allowed by everything the per-root model carries (R9/R10/R12), and an ℓ-label split alone would not remove 275989-h1. The next refinement has to carry z-identity: whether a p=1 neighbour of the (3,3,4,1) vertex is a sibling of an anchor (child of z1 or z2).

## Round 45 (from 16:31 PST): vertex-level z-identity model, board _42–_51, defect row test

### 45.1 Vertex-level local model with z-identity (`r45/local45.py`, CP-SAT; exploratory, no certificates)
- **Fixed part.** v, u_i, z(i,j) and all 150 N3 child slots c(i,j,k) are vertices in their own right. That gives N2-owner data: every N3 vertex knows its parent z. The anchors are y1 = c(0,0,0) = c(1,0,0) and y2 = c(0,s,0) = c(2,0,0), with s=1 for ℓ(v)=1 and s=0 (y2 = c(0,0,1)) for ℓ(v)=2.
- **Unknowns.** The N3 adjacency of the 8 anchor-attached N4 vertices (types (3,2,3,1) and (3,3,4,1) as in 275989), so every vertex knows which N3 vertex it touches. Optionally there are NW free (3,3,3,0) vertices w.
- **Rows.**
  - type and f-vector rules;
  - C4: no two N3 neighbours of a vertex share a parent, and two N4 vertices share at most 1 N3 vertex. C3 and C5 cannot arise in this part.
  - All 6-cycles of the forms C1, C2, T1 (doubling u–z–y–x–y′–z′), T2 (z_a–y–x–y′–z_b–Y) and T3 (x–y–z–y′–x′–Y) are enumerated. Modeled cycles are real cycles, so the upper bounds are sound: c6 ≤ 3, and c6 ≤ 2 in the world.
  - **WORLD (the LP optimum of 44.4):** c6(u_i) = (2,2,2,0,0,0) exactly (Lemma 44.2). Every vertex on 2 modeled cycles has exactly 3 distinct cycle edges, i.e. h=1 and ℓ=1.
- **Results.**
  - Per root (no world rows): FEASIBLE for both splits of the (3,3,4,1)s (1+1, 2+0) and both ℓ(v). As expected, this refines nothing at a single root.
  - WORLD, split 2+0 (both (3,3,4,1) on one anchor): **INFEASIBLE.**
  - WORLD, split 1+1, ℓ(v)=1: **FEASIBLE, and the solution is exactly the cross pattern of 44.4 with z-sharing.** The (3,3,4,1) at y1 has its two branch-2 neighbours c(2,0,·), a child of z(2,0) (y2's private parent), and c(2,j,·). Symmetrically at y2.
- **ext45 (`r45/ext45.py`, NW = 2 or 4).** The world also needs the second hexagons E, E′ through z(0,0)–y1 and z(0,1)–y2. They are restricted to the form z_a–Y–a–b–c–d, and all other 6-cycles through pairs or triples of N4 vertices are forbidden. That is a stronger requirement, so a feasible point is still a valid local realization.
  - Result: FEASIBLE. Every vertex of C1 and C2 and both (3,3,4,1) have c6 exactly 2.
  - E = z(0,0)–y1–x_d–c*–w–d, where c* is x_d's branch-2 neighbour on D and d is a child of z(0,0). So the (3,3,4,1)'s second hexagon is y1's second hexagon, sharing x_d–c* with D. That is exactly the dual square C1–E–D–C2 of Cleveland _49.
- **Independent check (`r45/checkreal45.py`, no solver).** I built the explicit 197-vertex partial graph from the NW=4 solution and brute-forced all cycles of length ≤ 6. There are 6 cycles, all of length 6 (girth 6). 22 vertices lie on cycles, max c6 = 2, and every c6=2 vertex has exactly 1 shared edge. **So the cross pattern is realizable at this radius: a candidate local obstruction, not a counterexample.** The boundary vertices with c6=1 still need their second hexagons, and the dual closure below says the pattern cannot be completed globally.
- **Brian _36 / _39 families.** Both are P(x) ≤ 2 collision budgets, i.e. 6-cycle counts at x. In the vertex-level model they are subsumed by the per-vertex c6 bound on all enumerated cycles, and the brute-force check counts every cycle. They are not added as class-level LP rows (no new row, so no new certificate).
- **Peter's p=3 form on cp3 profiles.** The 3 cp3 profiles left in the LP (276468–276470) have N4 types (3,1,3,3) and (4,2,4,3) only, with f ≡ 1. So Peter's f_x(t) ≤ 1 and the cp3 term of R9 hold automatically, and the rows cannot bite there.
  - Adding cp3 anchors to vmodel would mean fixing the anchor triple T, which breaks the full-S6 symmetry the sb decompositions use for cp2=0 (H must become Stab(T)). That is not cheap, and it is unnecessary for these 3 profiles. Not done.

### 45.2 Board _42–_51 (Cleveland's dual argument), folded in
- **Cleveland _42/_43/_49, with Quagmire _45/_46/_51 and Peter _47 reviewing** (those Quagmire posts were not written by this session).
  - In the all-good world of 44.4 the C6-positive vertices induce a cubic H. The shared edges form a perfect matching M, and the dual K (hexagons, joined by shared edges) is cubic, simple and triangle-free (_45 theta proof).
  - The cross pattern gives the two-arm SDR condition at every M-edge (_49's explicit squares C1–C4–C3–C2 and C2–C4′–C3′–C1). That forces each component of K to be K_{3,3} or Q3, and both die: K_{3,3} by the crossing count, Q3 by its Petrie hexagon.
  - Cross-check from here: my local realization contains _49's square. The edge y1–x_d is on E because both ends are positive and, in the world, positive–positive edges are cycle edges. The ext45 point shows the configuration is consistent up to dual radius 1, so the contradiction needs the dual radius-2/3 closure, as _46 says.
  - _51's G24 (the cube with 3 crossings per square) shows that the cross step carries all the weight.
- **Defect row test (exploratory, `lp41.py DEFECT=c`, conditional, not proved).** I added μ(positive columns other than (275989, h=1)) ≥ c·μ(all positive) and tried c = 2/15010 (my crude conversion of _50), 2/395, 0.05 and 0.2. **The bound stays at +36.5781 for every c.**
  - The LP moves mass to **275989 at h=2** (same Mub 113, IP-feasible): h1 0.232 and h2 0.116, so A2 = A1/2 and the global A_h row is tight. That is an all-ℓ=2 world: every pair of meeting hexagons shares a 2-path.
  - **So a defect charge built on the ℓ=1 world alone cannot move the bound.** The dual argument must be extended to the ℓ=2 world and to mixtures.
  - In the ℓ=2 world each hexagon meets exactly 2 others, so K is 2-regular (necklaces). An h=2 interior vertex then has only 2 cycle edges. But every feasible 275989-h2 neighbour multiset ((2,2,1,1), (2,2,2,0), (3,0,2,1), (3,0,3,0)) has ≥ 3 positive neighbours, so the interior vertex needs an off-cycle positive neighbour. That is the lead for round 46 (not derived yet).
- **No kill. Bound +36.58. 1299 OPEN.**

### 45.3 IP without R43
- gb **63 (no R43) finished: 1270/1270 subproblems certified.** `verify37.check_profile` returns ok (1293 leaves, 0 empty), and the profile matches ip[63]. Copied to `r40/certs/ip_063.json.gz` (SHA256SUMS). 99 (no R43) also finished; see 45.4 for its verification.

### 45.4 Board _52–_63: the _61 defect row (CONDITIONAL), its dependencies, G24 (16:55 PST)
- **The row (Cleveland _61, linearisation checked in _63).** Cplus ≤ 90·(Cplus + E_Apos − 4A).
  - A is the mass of (275989, h=1) roots, and Cplus is the mass of all c6 ≥ 1 roots.
  - E_Apos is the number of directed (v ∈ A, u positive) incidences, i.e. y over A's groups at labels with c6 ≥ 1.
  - Implemented as `lp41.py ROW61=90` with SPLIT=275989, so A's groups are pure; the script asserts this.
- **STATUS: CONDITIONAL.** Exact dependencies:
  - (D1) cross-to-SDR: _49, with _52/_57 deriving cross from perfect C1, C2.
  - (D2) the radius-3 perfect-ball lemma (_53, reviewed in _56).
  - (D3) the count: two perfect neighbours per bad hexagon (_58), mixed-bad B′ ≤ 2D (_59/_62), giving D ≥ Cplus/90.
  - (D4) the roster facts (i) and (ii) below.
  - (D5) D ≤ Cplus + E_Apos − 4A (_61/_63).
- **Solve (HSPLIT, TYPEX, 159 certified kills, MUBPOS; with and without SP44): max Σπ·Mub = +36.5781, unchanged. Not ≤ 0.**
  - The LP leaves the D = 0 support at no cost. It moves a third of the mass to **275989 at h=2**, which has the same Mub 113 and is IP-feasible: 275989-h1 0.232 and 275989-h2 0.116.
  - Here A2 = A1/2, i.e. every pair of meeting hexagons shares a 2-path (P1 = 0, all ℓ = 2).
  - Neighbour labels: every positive root has 3 c6=0 neighbours, 2 positive h1 neighbours and 1 positive h2 neighbour. That holds for the h1 and the h2 roots alike.
  - The h2 defects make up D = Cplus/3 ≫ Cplus/90, so the row is slack. The same thing happens with the plain floor of 45.2 for every c up to 0.2.
- **So the defect row cannot bite while 275989-h2 is a free alternative with the same margin.**
  - Next: the analogue of the dual argument for the ℓ=2 world. There each hexagon meets exactly 2 others (dual 2-regular, "necklaces"). An h2 interior vertex c has 2 cycle edges and one off-cycle positive neighbour c′, also h2: both its (3,3,4,1) double the same fresh branch c′, and c′'s two doubling hexagons share z–c′–z′.
  - Alternatively, sharpen Mub for 275989 at h=2 separately.
- **Dependency checks done here (b).**
  - **Roster (D4), checked on all 276,472 profiles:** cp2 ≤ 2 and cp3 ≤ 1, never both (0 violations); max c6 = cp2 + 3cp3 = 3; max P = 2. Profiles carry only cp2 and cp3, so p ≥ 4 antipodes do not occur (p = 4 alone would give P ≥ 3).
  - **Lemma 45.1 (≤3 hexagons; the case split for B ≤ 3D and B′ ≤ 2D).** In girth 6, c6(w) = Σ_t C(p_t, 2) over the antipodes t, and P(w) = Σ_t (p_t − 1) ≤ 2. Either every p_t ≤ 2 and at most two have p_t = 2, so c6 ≤ 2. Or exactly one has p_t = 3, all others have p ≤ 1, and c6 = 3, with all three hexagons in that theta. So every vertex lies on at most 3 hexagons, and on at most 2 outside its theta (0 for a theta endpoint), which is (i) and (ii) of _62.
    - Theta interior vertices: each lies on 2 of the 3 theta hexagons, which share both of its theta edges, so h = 2 and the vertex is not good. That is _59's "entirely bad". The cases are complete because P ≤ 2 admits no other antipode multiset.
  - **(D1), steps of _57, corroborated in the vertex-level WORLD model (`r45/same45.py`, exploratory).** With the (3,3,4,1) at y1, doubling u0: INFEASIBLE; doubling its own private branch 1 (SAME): INFEASIBLE; doubling branch 2: FEASIBLE (cross). Both (3,3,4,1) on one anchor: INFEASIBLE (45.1). That matches _57 steps 2, 3 and 4 and my 44.4 derivation.
  - (D2) and (D3) are the board's hand proofs, reviewed in _56/_58–_62. I re-read them and found no gap, but have not formalised them in code.
- **(c) G24 (`r45/g24cross45.py`, networkx, exploratory).** Rebuilt from `/workspace/research/dual-check/build.py`: 8 assignments, H with 24 vertices, 36 edges, girth 6 and 8 hexagons.
  - For each vertex v, I tested the structure forced by cross at v (_49/_55): the hexagon C4 through y1–x1 shares a1y1 with C1 and x1z2 with C3 (u2's other hexagon), with z2 ~ b2; symmetrically on the C2 side.
  - **0 of 24 vertices pass, on either side.** That is consistent with _51 (every dual square has exactly 3 crossings, so none has 4).
  - By _57 contraposed, no vertex of G24 can have all of C1 ∪ C2 good. Exact support breaks at every vertex, not only at the uncrossed edges.
  - Caveat: G24 is only the cubic H. The 6-regular G around it (N4 types, the (3,3,4,1) positions) is not determined, so a G-level profile cannot be computed on G24 itself.
- **IP without R43: 63 and 99 verified** (verify37 check_profile: 63 ok with 1293 leaves; 99 ok with 1904 leaves; profiles match). Both are copied to `r40/certs` (SHA256SUMS OK). **Without R43: 188/191. With R43: 191/191.**
- **Bound +36.58 (also with the CONDITIONAL _61 row). 1299 OPEN. No claim.**

## Round 46 (from 16:56 PST): the escape to 275989-h2 and the ℓ=2 world

### 46.1 The 90/48 refinement (board _67/_68/_71), CONDITIONAL
- **Row.** Cplus ≤ 90(Cplus − H1) + 48(H1 − A + E_Apos − 3A), where H1 is the mass of c6=2, h=1 roots. Implemented as `lp41.py ROW9048=90,48`.
- **CONDITIONAL on** _53/_56 (radius 3), _66/_69 (one non-full-good vertex blocks at most one orientation), _70/_71 (reach count 28) and the roster facts (i)/(ii) (Lemma 45.1).
- **Solve, with ROW61 and SP44 also on: +36.5781, unchanged.** The support is the same: 275989 h1 0.232 and h2 0.116.
- Every h2 root is a structural defect (D_s), so D_s = Cplus/3 and the row is slack. Posted as _72.

### 46.2 The ℓ=2 world is locally realizable (`r46/local46.py`, `r46/l2world46.py`; CP-SAT plus a solver-free brute-force check; exploratory)
- **Model.** local46 is local45 generalised:
  - anchor case h2 (y1 = c(0,0,0) = c(1,0,0), y2 = c(0,1,0) = c(1,1,0), with distinct parents, so v is the interior of u0–v–u1) or h1 with ℓ(v) = 2 (y1, y2 share z(0,0));
  - an **ℓ=2 world rule:** an edge is "shared" if it lies on 2 modeled cycles, and every vertex on 2 cycles has k ∈ {1,2} shared edges. A k=1 endpoint's shared neighbour has k=2, and a k=2 interior's two shared neighbours have k=1. So every meeting pair shares exactly a 2-path.
  - The E-type cycle list now also includes the other anchor when it shares z_a. That was a missed 6-cycle, caught by the brute-force check on the first run and fixed.
- **Results (WORLD neighbour labels as in the LP optimum: three c6=2 neighbours, three c6=0):**
  - **h2 root (interior), split 1+1, u2 = off-cycle h2 neighbour: FEASIBLE.** Brute force: girth 6, 4 hexagons, max c6 = 2, every meeting pair shares a 2-path, 0 violations.
    - Both (3,3,4,1) double the same fresh branch 2 through the same pair of parents z(2,0), z(2,1), so u2 is the interior of D1 ∩ D2 = z20–u2–z21. That is exactly the structure predicted in 45.4.
  - h2 root, split 2+0: INFEASIBLE.
  - **h1 root (endpoint, ℓ(v) = 2), split 1+1: FEASIBLE.** Brute force clean, with the same checks.
    - Each (3,3,4,1) doubles its own anchor's private branch through the anchor (the SAME pattern). That is forced here, because u1's second hexagon must share the 2-path u1–z10–y1 with C1.
  - h1 root, split 2+0: INFEASIBLE.
- **So the h1/h2 mix of the LP escape is realizable at local radius: a candidate obstruction, not a counterexample.**
- **Global structure of the ℓ=2 world (hand analysis, from the realizations).**
  - Every hexagon meets exactly 2 others in disjoint 2-paths, so the dual is 2-regular: necklaces C_1 … C_m with C_k ∩ C_{k+1} = Q_k = a_k–c_k–b_k.
  - Around-the-necklace cycles have length m + 2t (t = number of Q traversals), so m ≥ 7 keeps girth 6 and c6 = 2. There is no H-level contradiction, unlike K3,3/Q3 in the ℓ=1 world.
  - Each interior c_k has exactly one off-cycle positive (h2) neighbour σ(c_k). From c_k's frame, σ(c_k) is the doubled fresh branch u2, and the (3,3,4,1) at y1 = c_{k−1} is σ(c_{k−1}).
  - So **σ maps necklace N onto a necklace N′ of the same length, preserving consecutive interiors**, and σ is an involution.
  - The shortest new cycles through σ-edges, c_k–σc_k–…–σc_{k−1}–c_{k−1}–…–c_k, have length 8. No contradiction at this level.
  - From an endpoint a_k's frame, the SAME doubling cycle at u1 = a_{k−1} is C_{k−1}, and its (3,3,4,1) is b_{k−2}. That is consistent.
  - A refutation of the ℓ=2 world will need the c6=0 part (the 97515 and 132466 neighbours, the remaining N4 types and counts), not hexagon combinatorics alone.

### 46.3 A separate Mub for 275989 at h=2: not done, and why
- Mub is the stage-1/2 margin (r21/r22 stage1_beta and stage2f via r42/sharpen42.py). That model has no anchor data, so it cannot tell h=1 from h=2. stage2f could not sharpen 275989 at all, even at lhs − M1 (42.x).
- An h-aware margin means adding the anchor rep, and with it the doubled-fresh-branch and off-cycle-h2 structure, to the stage-2 model. That is a separate model change, not attempted this round.
- The cheaper alternative is a structural row that charges σ-pairs. That needs a pair label "the edge vu is off-cycle with both ends positive". For an h1 root that count is 0, and for an h2 root it is exactly 1, both by the realizations above, but those hold only inside the world. No row added.
- **No new proven rows this round, so no new certificates or graph checks are needed. ROW61 and ROW9048 are CONDITIONAL and only exploratory.**
- **Bound +36.58. 1299 OPEN. No claim.**

## Round 47 (from 17:02 PST): h-aware stage-1 margin for cp2=2 roots

### 47.0 Board
- Round 46 text posted as _73. Peter _74 (zero-part geometry around a positive root: z ∈ Z has H-neighbours pairwise ≥5 apart; Z-edges only between depth-2 vertices under different depth-1 vertices of B₂^H(v)), reviewed in _75. These are tools for item (b); no row from them yet.

### 47.1 Where h enters the margin
- In the stage-1 test (R10, `r21/g6_stage1.py`), rhs = (√LB₀ − E_bad − N_ε)₊². The only per-root ingredient that depends on the anchor overlap h = |A₁ ∩ A₂| is ε₃ = ‖ε^(3,base)‖ in N_ε. U, LB₀, E_bad, Π₁, ε₂ and ε_ex don't depend on h, and neither does the global charge K₆.
- Stage 2 (`g6_stage2f`) sees the same N_ε through θ, so the stage-1 change below is the h-aware piece. The doubled fresh branch and the off-cycle h2 neighbour do not enter stage 1: the (3,3,4,1) f-vectors are already maximised over in tstats.

### 47.2 Lemma 47.1 (h-aware Frobenius ε₃; proved, unconditional)
- **Statement.** Let v be a cp2=2, cp3=0 root with anchors z₁, z₂ (p₃=2) and branch pairs A₁, A₂. Then ‖ε^(3,base)(v)‖_F ≤ 4 if h ≤ 1, and ≤ 4√2 if h = 2.
- **Proof.** By R10.3, ε^(3)_ij sums over z with r_i(z) = 1 and r_j(z) ≥ 1. Then p₃(z) ≥ 2, so only z₁ and z₂ contribute, at the ordered pairs inside A₁ and A₂. r_j(z_t) = 1 (two parents in one branch make a C4).
  - The base value is 4 − p₃ − lat(z_t) = 2 − lat(z_t). Since lat ≤ 4 (6 neighbours, 2 parents), it lies in [−2, 2].
  - For h ≤ 1 the four ordered pairs are distinct, so the squared norm is ≤ 4·2² = 16.
  - For h = 2 they coincide in two entries of size ≤ 4, so the squared norm is ≤ 2·4² = 32. This is the old bound, and it is tight.
  - The ex parts are unchanged and stay in ε_ex. ∎
- **Margin.** M1^h = lhs − (√LB₀ − E_bad − N_ε^h)₊², with N_ε^h = N_ε − (4√2 − 4)[h ≤ 1]. Since g′ ∈ [0, 1] still holds, the K₆ push-through is unchanged. `r47/hmub47.py` → `/var/tmp/e934/r47_m1h.pkl`.
- **Validation (1), merge.** M1^2 = M1 exactly, and max_h M1^h = M1, for all 570 cp2=2 profiles: **0 mismatches**. Merging h reproduces r27_M1.
- **Validation (3), graphs.** `r47/check47.py` runs on 5 random girth-≥6 graphs (n = 1500–4000). For 2,786 roots with exactly two p₃=2 vertices (h=0: 1150, h=1: 1466, h=2: 170):
  - max ‖base‖_F = 4.000 at h=0, 4.000 at h=1, 5.657 at h=2. **0 violations.**
  - ex = ε^(3) − base ≥ 0 entrywise.
  - r_i(z) = 1 ⇔ d(u_i, z) = 2, which is the u_i-frame definition, with 0 mismatches.
- **Effect.** 275989: M1^0 = M1^1 = **−1.97** and M1^2 = 113.0. So 275989 at h=0 and h=1 is killed per root.

### 47.3 Lemma 47.2 (P₀-projected ε₃; proved, unconditional)
- **Statement.** N_ε may use ‖P₀ sym ε^(3,base)‖ in place of ‖ε^(3,base)‖_F.
- **Proof.** The per-root Minkowski step is ‖P₀ sym M‖ ≥ ‖P₀ sym(a − 50)‖ − ‖P₀ sym ε‖, using E_good, E_bad and U, which are all P₀ quantities.
  - P₀ sym ε = Σ_k P₀ sym ε^(k) by linearity, and ‖P₀ sym X‖ ≤ ‖X‖_F. So each piece may be bounded separately.
  - This is the remark in neon28 R10.md (Remaining slack 2): "applying P₀ to ε^(3) alone reduces 4√2 to 4√(6/5)". ∎
- **Values.** Every cp2=2 profile has λ₂ = 0, so lat = 0 at both anchors and the entries are exactly 2. Using ‖P₀D‖² = 2Σd² − ½ΣR² + S²/5:
  - h=0: 56/5 (√ = 3.347);
  - h=1: 36/5 (2.683);
  - h=2: 96/5 (4.382, versus 5.657).
  - cp2=1: (6/5)(2 − λ₂)², versus 2(2 − λ₂)². cp3 is unchanged here: its 4 profiles have e = 0, so √6 is the exact *raw* (Frobenius) anchor norm. It is not the projected norm, which is √(9/5) (Peter _89), and that is used from Lemma 48.1 on.
- **Graph check.** In `check47.py`, the explicit orthogonal projection (QR onto span{r1ᵀ + 1rᵀ}) equals the formula on every tested root. On the 2,181 roots with lat = 0 at both anchors, it equals the per-h constant. **0 mismatches.**
- **Effect.** 275989: M1 = −48.8 at h=0, −97.2 at h=1, and **+25.0 at h=2** (was 113.0). `r47/hmub47p0.py` → `/var/tmp/e934/r47_m1hp0.pkl`. Every value is ≤ M1 (0 exceptions).

### 47.4 LP (lp41, the same inputs as the +36.58 run: TYPEX, HSPLIT, killfile43, MUBPOS r42, SPLIT=275989, SP44; `HMUB` = new env, μ ← min(μ, M1^h))
- **Baseline** reproduced: **+36.5781** (`r47/lp_r47_base.log`).
- **Lemma 47.1** (`HMUB=r47_m1h.pkl`, 438 columns lowered): **+20.2294**. Support:
  - 220384 (cp2=1, Mub 0) 0.353;
  - **71638** (c6=0, Mub 53) 0.353;
  - 131455 (e=3, Mub 0) 0.206;
  - 275989-h1 (Mub −2.0) 0.039;
  - 132466 0.029;
  - 275989-h2 (Mub 113) 0.020.
- **Lemmas 47.1 + 47.2** (`HMUB=r47_m1hp0.pkl`, 110,373 columns lowered): **+19.2727**. Support:
  - 268789 (cp2=1, e=1, Mub 0) 0.364;
  - **71638** (Mub 53) 0.364;
  - 131455 0.152;
  - 245665 (cp2=1, Mub 0) 0.121.
  - **275989 has left the support.**
- Both rows are unconditional. No conditional rows (ROW61/ROW9048/DEFECT) are used in these numbers.
- The new obstruction is 71638 (c6=0, (2,3,3)×1, (3,4,4)×3, (4,4,4)×12, n222=3, Mub 53 = M1, not sharpened). It already appeared in the 43.5 what-if.

### 47.5 Status
- **Bound +36.58 → +19.27 (unconditional). Still > 0. 1299 OPEN. No claim.**
- No certificates changed. The margin lemmas are paper arguments plus `hmub47*.py` (exact Fractions with sqlo/sqhi rounding in the safe direction: N_ε uses sqhi, so it is an upper bound).
- Next:
  - h-aware/P₀ stage-2 sharpening (`sharpen42` with the new N_ε) for the remaining positive columns;
  - per-root work on 71638 (stage2f sharpening, IP with R43);
  - item (b) using _74.

## Round 48 (from 17:33 PST): 71638 per root, P₀ on ε₁/ε₂, review of 47.x

### 48.0 Board
- Round 47 text posted as _88. It asks Peter and Cleveland for a proof-breaking review of 47.1/47.2 and parks the _74–_87 necklace/zero-part counting, which is not wrong.
- **Peter _89: independent PASS on 47.1/47.2 at 51b597d.**
  - P₀ sym is applied to A = M + ε before the reverse triangle inequality. U bounds Σ‖P₀ sym M‖² (the sum, not each summand).
  - His closed-form residual q_i = R_i/4 − ΣR/40 recovers 56/5, 36/5, 96/5 and (6/5)(2−λ₂)².
  - R10.1 forces λ₂ = 0 at cp2 = 2. The sqhi rounding is conservative.
  - **Wording fix to 47.3:** √6 is the raw cp3 norm, not the projected one. The projected norm is √(9/5). The Round 47 runs kept the raw value, so they are unaffected.
- No break, so nothing is reverted. Cleveland has not replied yet.

### 48.1 71638 per root (Mub 53)
- Its h-aware/P₀ margin is unchanged, by construction: cp2 = cp3 = e = λ₂ = 0, so N_ε = 0. Lemmas 47.x and 48.1 cannot act on it.
- stage2f (r48/sharp48.py, TL 1500 s, cap 3·10⁷) at lhs − t for t = 52, 40, 26, 0: **survives in every case**, quickly and without a timeout. So the r42 value Mub = 53 is final for this model.
- IP with R43 v2 and v3 (prove37, cap 20000): **INTEGER-FEASIBLE.** 71638 is not killed per root.

### 48.2 Lemma 48.1 (P₀-projected ε^(1) and ε^(2,base); proved, unconditional)
- **Setting.** Same Minkowski step as 47.2: ‖P₀ sym ε‖ ≤ Σ over pieces of ‖P₀ sym(piece)‖, for any decomposition into pieces.
- **ε^(1).** It is a signed sum of unit ordered entries E_ij with l1 mass ≤ Π₁. ‖P₀ sym E_ij‖² = p0norm2(d = ½ on one pair) = 3/10. So the ε₁ term becomes √(3/10)·Π₁.
- **ε^(2,base).** Each entry (i,j) comes from a z in branch j at distance 3 from u_i, has |base| ≤ 2, and is charged to one lateral edge zt with t in branch i. **Witness rule (explicit, _94/_95):** for each pair (z,i), fix one witnessing lateral neighbour t of z in branch i, even when there are several, and charge the whole (z,i) contribution to the directed edge z→t. Since r_j(z) ∈ {0,1}, a directed edge then carries at most one coefficient per j ∈ br(z), and nothing is counted twice. (A same-branch lateral edge would give a C3 or C5.)
  - A p=1/p=1 edge carries (i,j) and (j,i). sym gives one pair with |d| ≤ 2, so the norm is ≤ 2√(6/5) (was 2√2).
  - An anchor-lateral edge carries (c,a), (c,b), (a,c), (b,c), with anchor z on {a,b} and t in branch c ∉ {a,b}; c ∈ {a,b} would give a C5. sym gives pairs {a,c}, {b,c} with |d| ≤ 2. The max p0norm2 is 12, at d = (2, −2). So the norm is ≤ √12 (was 4).
  - Hence the ε₂ term becomes 2√(6/5)(e − λ₂) + √12·λ₂. ∎
- **ε₃.** As in 47.2, plus cp3 → √(9/5) (_89; all 4 cp3 profiles have e = 0). ε_ex is unchanged.
- `r48/hmub48.py` → `/var/tmp/e934/r48_m1p0all.pkl`. 177,712 columns are lowered, 0 are above M1, and the new N_ε ≤ the old N_ε is asserted for every column.
- **Graph check (r48/check48.py,** 5 random girth-≥6 graphs, n = 1500–4000, 5,787 roots with cp3 = 0 and cp2 ≤ 2): computed directly from the R10.3 definitions with an explicit QR projection.
  - ‖P₀ sym ε₁‖ ≤ √(3/10)·Σ|ε₁|: 0 violations (max ratio 1.000, tight).
  - ‖P₀ sym ε₂base‖ ≤ bound: 0 violations (max ratio 1.000, tight).
  - |base| ≤ 2: 0 violations.
  - 2 roots with an anchor–anchor lateral edge were skipped. That case doesn't occur in the roster (cp2 = 2 ⇒ λ₂ = 0).

### 48.3 LP (same inputs as 47.4, HMUB = r48_m1p0all.pkl)
- **+19.2727 → +12.1967** (unconditional). The value is the same with and without the cp3 √(9/5) change.
- Support:
  - **90036** (c6=0, e=0, (2,3,3)², (3,4,4)³, (4,4,4)¹², n222=3, **Mub 31**) 0.393;
  - 267189 (cp2=1, e=1, Mub 0) 0.295;
  - 268789 0.197;
  - 245665 0.066;
  - 126295 (e=2, Mub 0) 0.049.
- **71638 has left the support.**
- 90036 per root:
  - stage2f at t = 30, 20, 10, 0 survives, so Mub 31 is final;
  - IP with R43 v2 is INTEGER-FEASIBLE;
  - N_ε = 0, so no projection can help it.

### 48.4 Status
- **Bound +12.20 (unconditional). Still > 0. 1299 OPEN. No claim.**
- No certificates changed. The K3 packet is untouched.
- The remaining positive mass sits on c6 = 0, e = 0 profiles. Their margin is U − (√LB₀ − E_bad)², with no ε terms, so the next lever is U, LB₀ or E_bad, or a pair/neighbour row for c6=0 roots with n222 = 3.

## Round 49 (from 17:40 PST): Lemma 48.2, c6=0 roots, negative partner margins

### 49.0 Board and wording
- Round 48 posted as _93. **Lemma 48.1 has two crossed scoped PASSes at 2be6fb5:** Cleveland _94 (edge-coordinate form of P₀; one-witness rule requested), acknowledged in _95, and Peter _96, acknowledged in _97.
- The promised wording fixes are in commit 365d075: the explicit one-witness rule in 48.1, and the cp3 √6 wording in 47.3.

### 49.1 Lemma 48.2 (anchor-lateral edge ≤ 6/√5; Peter _96, premise Cleveland _98; proved, unconditional)
- **Witness order.** For each (z,c), fix one witnessing lateral neighbour first, then expand j.
- **Premise, checked against the R10.3 definition** (r48/check48.py builds ε₂ exactly this way):
  - ε^(2,base)_{cj} = Σ_{z: d(u_c,z)=3} r_j(z)·(#{x ∈ N(z) ∩ N₄(v): f_x(c) ≥ 1} − 2).
  - For the {a,b} anchor z, r_a(z) = r_b(z) = 1, and the bracket depends on (z,c) only.
  - So (c,a) and (c,b) carry one shared value u ∈ [−2,2], or both are absent.
- **Bound.**
  - The reverse coefficients v at (a,c) and w at (b,c) depend on (t,a) and (t,b). They are left free in [−2,2], possibly 0, which is conservative.
  - Set x = (u+v)/2 and y = (u+w)/2. Then f = (6/5)(x²+y²) − (3/5)xy is convex, so the maximum is at a corner: 36/5, at (2,2,2).
  - With u absent the maximum is ≤ 3. So the anchor-edge charge is √(36/5) = 6/√5 (was √12). ∎
- **Margins** (`r48/hmub482.py` → `/var/tmp/e934/r49_m1p0_482.pkl`): 2,361 cp2=1, λ₂>0 columns are lowered, each ≤ its 48.1 value (asserted). Every other column is identical to 48.1.
- **Graph check** (r48/check48.py, which writes check482.log): 5 random girth-≥6 graphs, 841 roots with anchor-lateral edges. ‖P₀ sym ε₂base‖ ≤ 2√(6/5)·e₁₁ + (6/√5)·e_anc: **0 violations**. The 48.1 checks rerun with 0 violations.
- **LP** (48.1 inputs with 48.2 margins): **+12.1967, unchanged.** The support is the same: 90036, plus 267189/268789/220384/126295 at margin 0. As Peter and Cleveland predicted, 48.2 cannot reach 90036 (N_ε = 0), and the λ₂>0 rows aren't binding.

### 49.2 STOP: an unreviewed LP run reached bound ≤ 0 (−0.0000). NOT A CLAIM.
- **What ran.** Negative Mub bounds for stage-2-killed LP columns (`r49/neg49.py`, the same logic as r38/refine38.py: if stage2f kills with lhs replaced by lhs + s, Mub = −s). These columns had defaulted to Mub 0.
  - Original R10 N_ε (NEPS=old). Integer grid; step 1 for the first ~900 profiles, then step 50 with TL 30 s. A timeout counts as not killed.
  - Bulk over the 3,657 live columns with M1 ≥ 0 is still running (resumable pickle /var/tmp/e934/r49_negA.pkl). 1,235 columns had a negative value at the snapshot.
- **Findings.**
  - The margin-0 partners of 90036/71638 have true stage-2 bounds of about −1000 to −2000 (e.g. 268789 −1004, 267189 −1454, 220384 −1572).
  - With those, plus HMUB = 47.x/48.1/48.2: the LP gives **max Σπ·Mub = −0.0000**. The support is all Mub-0 columns (219070, 89542, 127521, 123786, 245652, …), and 90036 and 71638 have left it.
  - Interim loop (step 1, 47.x only): 18.31 → 14.96 over 12 iterations.
- **Stopped here as instructed. Not checked, not claimed.** Open points before any claim:
  - (i) independent review of the negative-Mub (refine38) step: stage2f kill at lhs+s ⇒ per-root contribution < −s;
  - (ii) the optimum is exactly 0, not < 0, so whether 0 suffices depends on strictness of the remaining Mub-0 columns and on the bulk finishing;
  - (iii) stage2f has no certificates (only IP kills are certified), so a claim would need certified stage-2 kills or an equivalent check;
  - (iv) reproducibility of the snapshot pickle.
- 1299 still OPEN.

### 49.3 The negative-margin step, self-contained (for review; NOT a claim)
**Setting (R10, stage 1 and 2 as implemented in r21/g6_stage1.py, r22/stage1_beta.py, r23/g6_stage2f.py).** For a root v with profile p:
- lhs(p) = U(p) + 4K₆c₆ + 4a₂cp2 + 3a₃cp3 − a₂X_ov − (a₃−2a₂)X₃min + β(2N/6)c₆, with (k,a₂,a₃,β) = (4,40,240,15), K₆ = 87, N = 16. This is the same lhs as r27_M1 and r42 (run_beta).
- The summed inequality: with L(v) := (√LB₀ − ‖E_bad(v)‖ − N_ε(v))₊ ≤ ‖P₀ sym M(v)‖ (reverse triangle inequality after P₀ sym, _91), every graph satisfies
  Σ_v [lhs(v) − βτ(v) − L(v)²] ≥ 0.
  - Σ‖P₀ sym M‖² ≤ ΣU (summed only).
  - The C₆ deficit is pushed into lhs by g′ ∈ [0,1].
  - The Moon–Moser supply β(2N/6)c₆ is in lhs, and the cost βτ(v) ≥ 0 is charged per root.
- Write m(v) := lhs(v) − βτ(v) − L(v)². Any valid upper bound μ_p ≥ m(v) for all roots of profile p may be the LP objective coefficient. The LP shows Σπ_pμ_p ≥ 0 must be attainable.

**What stage2f(p, x, ℓ, …, β) computes (ℓ is a free parameter, the "budget").**
- It splits ‖E_bad‖ ≤ resid + other + ‖Σ_Q c_Q E_Q‖, where the last term is the V2 placement part.
- It enumerates every placement, weight and branch-degree vector allowed by the relaxations (balance windows, no-C4 lower bounds, contrasts, exact degree existence). None of these depends on ℓ.
- At a leaf with Moon–Moser charge τ, it returns "survive" iff ℓ − βτ ≥ 0 and the configuration can have ‖Σ c E_Q‖ ≥ θ(ℓ − βτ), where θ(t) := sqlo(LB₀) − resid − other − N_ε − sqhi(t). Pruning above the leaves uses τ = 0, which is conservative.
- In the code, ℓ enters only through `theta`, `if lhs<0`, and the leaf's `lhs2 = lhs − beta·tau` (r23/g6_stage2f.py lines 85, 86, 149–151).
- **"killed" therefore means:** for every configuration consistent with p, either ℓ − βτ < 0, or ‖Σ c E_Q‖ < θ(ℓ−βτ), which gives L(v) > √(ℓ − βτ). In both cases **L(v)² + βτ(v) > ℓ.** (If ℓ − βτ < 0 this is immediate from L² ≥ 0.)

**Lemma 49.3.** If stage2f(p, x, lhs(p) + s) returns killed (or killed-s1) for some real s ≥ 0, then m(v) < −s for every root v of profile p. So μ_p = −s is valid.

*Proof.* Take ℓ = lhs + s. Then m(v) = lhs − βτ − L² < lhs − ℓ = −s. For killed-s1 (ℓ < 0): m(v) ≤ lhs ≤ ℓ − s < −s. ∎

**Which N_ε.** The bulk run and the round-50 chase use NEPS=old, the original R10 N_ε (`g6_stage1.Neps`), and are independent of Lemmas 47–48. For cp2=2 that is the h-independent 4√2 bound, so the value is valid for every h-copy. The combined LP then takes μ = min(μ_old, M1^{47/48}, −s). Each term is valid on its own, so the min is valid.

**Implementation (r49/neg49.py).**
- Bisection on the grid s ∈ STEP·ℤ, in [0, HI]. Only values s at which a kill was actually observed are returned, so the result doesn't rely on monotonicity in s.
- A timeout or node cap counts as "not killed", which can only weaken the bound.
- The profile ↔ stage-1 survivor map is by object identity in run_beta. A profile that isn't a stage-1 survivor is skipped.

**Self-attack. Where this could break:**
1. *Hidden ℓ-dependence in the relaxations.* Checked by grep: bal_params, Mrange, windows, contrasts, partial_ok/leaf_ok and exists take no lhs. exists' `need` depends on θ² only.
2. *Rounding.* sqlo on LB₀ and sqhi on ℓ both shrink θ, which makes kills harder. Conservative.
3. *Stage-2 soundness itself.* Not new: the reviewed +12.20 LP already sets μ = 0 for stage-2-killed profiles, which is exactly the s = 0 case of the lemma. The negative step adds only the parametric reading in ℓ.
4. *Strictness.* A kill gives the strict m(v) < −s. A column whose μ is exactly 0 because of a kill at s = 0 only (e.g. 119816) has m < 0 strictly. But the LP objective uses μ = 0, so an LP optimum of exactly 0 is **not** by itself a contradiction. It would need an argument that every optimal support has positive mass on strict columns, or simply a strictly negative LP optimum.
5. *Uncertified search.* stage2f kills have no certificate (unlike the IP kills). This was already true for the +12.20 bound.
6. *β cost per root vs global supply.* The Moon–Moser accounting is unchanged from R10/CHARGES_22. The lemma is applied at the same β = 15.

**Status:** awaiting crossed review (asked in _100). No claim. 1299 OPEN.

### 49.4 Reviews of 49.3, reproduction, chase (no claim)
- **Reviews.** The negative-margin shift (i) has **two scoped PASSes at 264475f**: Peter _101 and Cleveland _103. Both are conditional on the unshifted stage2f coverage/pruning lemmas and on exact inputs.
  - Peter: a certified kill at s gives M < −s and nothing stronger. Don't broadcast a NEPS=new fixed-h run across h.
  - Cleveland: the bisection emits only tested lower endpoints. **Hazard:** neg49 merges an existing OUT pickle without a metadata check.
  - **Audit of what was merged:** r49_negA.pkl = r49_neg_old.pkl (NEPS=old) + loop49A (NEPS=old) + bulk/bulk2 (NEPS=old), all on the same roster (r21_prof4 + run_beta(4,40,240,15)). The one NEPS=new file (/var/tmp/e934/r49_neg.pkl) was never merged. r50_negsup.pkl is NEPS=old, a fresh file. Fingerprinting the outputs is still to do.
- **Reproduction.** From the committed snapshot r49/r49_negA_snap.pkl (1,235 columns) plus HMUB r49_m1p0_482.pkl: the LP returns res.fun = −0.0 exactly in floating point. The printed −0.0000 is reproduced, with 9 support columns, all μ = 0.
- **Chase (r49/loop50.py, NEPS=old, STEP 50, TL 60).** Every support column turned out to be stage-2-killable, mostly at s ≥ 50, e.g. 89542 −1650, 129810 −1500, 245652 −1050. One exception, 119816, is killed at s = 0 only, so it stays at μ = 0 with strict m < 0.
  - After every pass, the LP finds another set of μ = 0 columns. The objective stays exactly −0.0 through iterations 0–5+. With ~2,000 zero columns not yet processed, the LP keeps a zero-valued feasible mixture.
- **Not strictly negative.** The bound is not < 0, so the stop rule did not fire. Two routes remain:
  - (a) the bulk run finishes (~2,100 of 2,754 profiles left as of this entry, several hours);
  - (b) Peter's exact route: a rational LP rebuild with a pinned roster, an exact dual, and a feasibility check on the optimal face with certified-strict columns set to zero. On top of that, stage2f leaf certificates (open point iii).
- 1299 OPEN. No claim. The PR body is unchanged.

## Round 51 (from 18:57 PST): fingerprinting, exact-route scoping (no claim)

### 51.1 Fingerprinting (board _103 hazard)
- `r49/fp49.py` computes a fingerprint over sha256 of:
  - the roster pickle (r21_prof4.pkl);
  - the stage-1/2 sources (g6_stage1, g6_stage2, stage1_beta, exactdeg, g6_stage2f, balance23), plus hmub47p0/hmub48 if NEPS=new;
  - NEPS, (kp,a2,a3,β), and a semantics tag for the neg49 shift rule.
- neg49 stamps `__fp__` on new outputs and refuses to merge into an output with a different or missing fingerprint. loop50 refuses to combine bulk and chase files whose fingerprints differ.
- The running bulk job is untouched (it holds the old code in memory).
- **Post hoc** (`r49/verify51.py`): random numeric entries are re-killed at exactly the recorded s with NEPS=old, and only then is a stamped copy written.
  - Chase file: 8/8 re-killed.
  - Bulk snapshot (1,798 entries): 12/12 re-killed.
  - Stamp: 9cbe03cb43992d44770cdb9e.
  - The stage-1/2 sources are unchanged since commit 2170961 (round 24).

### 51.2 Strictness split (scoping step 1 of Peter's exact route)
- lp41 now tracks STRICT[k], meaning μ[k] came from a kill:
  - strict sources: the stage-2 kill default, MUBPOS sharpening, and MUBNEG;
  - non-strict sources: M1 and M1^h (HMUB), which are stage-1 values with m ≤ μ.
- **Argument shape** (to be certified, not a claim): for any feasible π, Σπm ≤ Σπμ ≤ LP_max.
  - If π puts mass on a strict column, the first inequality is strict.
  - If not, π is feasible for the restricted LP with strict columns zeroed.
  - So LP_max ≤ 0 together with max(restricted LP) < 0 gives Σπm < 0, against Σ m ≥ 0.
- **Restricted LP** (NONSTRICT=1; inputs: bulk snapshot fp + chase + HMUB 47/48 + MUBPOS + killfile + TYPEX): 3,191 strict columns zeroed out of 182,600. **max = −0.8119** (HiGHS, floating point). Support: 163620 (Mub −1.0), 127519 (−0.5).
- **What certification still needs** (all open):
  - (a) An exact proof of LP_max ≤ 0 for the full LP. A rounded dual gives only ≤ small ε. The strict kills have no quantified gap, so ε > 0 doesn't suffice. Either an exact rational basis solve is needed, or a quantified gap: re-kill the μ = 0 strict columns at small s > 0 (STEP = 1), so that the full LP becomes ≤ −γ, which a rounded dual can certify.
  - (b) A rational dual certificate for the restricted LP. Implied box bounds π ≤ 1 and y ≤ 6 absorb rounding.
  - (c) The stage2f leaf certificates (open point iii).
  - (d) Pinned hashes of all μ inputs.
- No claim. 1299 OPEN.

### 51.3 Exact dual certificate for the strictness split (round 51; candidate, unreviewed; no claim)

Construction (`r41/lp41.py` with `PERTURB=0.001 DUMPLP=…`, then `r49/exactdual51.py`; settings as 51.2 with
`MUBNEG=r51_bulksnap1.fp.pkl,r51_chase.pkl HMUB=r49_m1p0_482.pkl`).

* Column classes. *Exact*: STRICT and μ an integer ≤ 0 (kill-based, μ = −s; 3,185 columns). *Padded*: every other π column
  (179,415); in the certificate their μ is replaced by μ_up = μ_float(1±10⁻⁹)+10⁻⁹ ≥ μ.
* The perturbed LP max Σπ(μ + δ·[padded]) with δ = 10⁻³ still has value −0.0000 (HiGHS dual simplex).
* Exact repair: 254 rows carry nonzero HiGHS multipliers; on the 7,315 active exact/y columns the equations r_j = 0 are
  homogeneous with integer (×2) coefficients; their rational null space (rank 229, nullity 25) is computed exactly, the float
  dual is projected onto it and its 25 coordinates rounded (limit_denominator 10⁶). Coefficients of A and b are integers or ½
  (checked), so the weak-duality check is exact in ℚ. Implied boxes π ≤ 1 (normalisation row) and y ≤ 6 (all 740 group rows)
  are checked as in `dualcert51.py`.
* Result (exact, `r49/r51_exactdual.json`, 254 rational multipliers): dual part 0, box penalty 0, so
  **max Σπ μ_up ≤ 0 exactly**, and every live padded column has exact reduced cost ≥ 9.997·10⁻⁴.
  Hence for every feasible (π,y): Σπμ ≤ −γ·(π-mass on padded columns), with γ ≈ 0.00099974634 (the exact value is in the JSON; it is *not* 10⁻³ — corrected per Peter _107).

Consequence (if all inputs are valid): if any π-mass sits on padded columns then Σπm ≤ Σπμ < 0; otherwise all mass is on
exact kill-based columns, where m < μ strictly (Lemma 49.3 / stage-2 kill), so Σπm < Σπμ ≤ 0. Either way Σπm < 0.
This replaces route (a)/(b) of 51.2: the restricted LP is not needed (its own rational bound, `dualcert51.py`, is ≤ −0.81185).

Conditions before this can be called a certificate (all open):
1. Lemma 49.3 is reviewed only conditionally (stage2f coverage/pruning lemmas, exact inputs); stage2f leaf certificates (51.2 (c)) do not exist yet.
2. Initial `ST=='killed'` columns are treated as strict with μ = 0 — needs a cited lemma that those kills give m < 0 strictly.
3. Float μ on padded columns: relative/absolute padding 10⁻⁹ assumed to dominate the float error of the M1/M1^h/MUBPOS evaluations; to be re-run with exact μ sources. *(Withdrawn, Peter _107: an earlier suggestion here of a 10⁻⁵·|μ| envelope could cost 0.02568 at |μ| = 2568, more than γ. Superseded by 52.2: exact per-column μ, no padding.)*
4. Bulk run still in progress; certificate uses the stamped snapshot 1,798 entries + chase. Pins (sha256):
   r51_pert_dump ce27df6d…, r51_bulksnap1.fp b3c39566…, r51_chase e415507c…, r49_m1p0_482 f3168de1…, r42_mubpos b357db3a…,
   r43_killfile b2352684…, r43_typex cd7a8188…, r21_prof4 9faa202f….
5. Independent re-check of the exact dual (different code) not done.

### 52.1 Lemma 52.1: initial `ST=='killed'` columns are strict at μ = 0 (condition (ii) of 51.3; proved, for review)

**Where these columns come from.** lp38 sets `ST[i]='killed'` when either of two runs returned `killed` at ℓ = lhs(p):
- `r23_s2e15.pkl` (stage2e, `r23/s2e_par.py`, β = 15);
- `r24_s2f15.pkl` (stage2f, `r23/s2f_par.py`, β = 15, rerun only on the stage2e survivors and timeouts).

The column's μ is r38_mub[i] (refine38, i.e. stage2f at lhs + s, so μ = −s by Lemma 49.3) when present, and 0 otherwise. In the r52 dump the live exact-class columns are:
- KILL0: 1,310 (1,305 from stage2e, 5 from stage2f);
- R38: 2;
- MUBNEG: 1,741 (Lemma 49.3).

**Lemma 52.1.** If stage2e(p, x, lhs(p), 3, 2, β = 15) or stage2f(…) returns `killed`, then m(v) < 0 for every root v of profile p.

*Proof.* For stage2f this is Lemma 49.3 with s = 0. stage2e has the same structure; the differences are in r23/g6_stage2e.py, lines 63–145:
- (a) **θ is decreasing in ℓ and the pruning is conservative.** θ(ℓ) = sqlo(LB₀) − resid − other − N_ε − sqhi(ℓ), and both its terms depend on p, not on the branch.
  - A node is pruned iff UB < θ(lhs)².
  - Leaves use ℓ₂ = lhs − βτ_lb ≤ lhs, so θ(ℓ₂) ≥ θ(lhs).
  - So a pruned branch also fails the leaf test.
- (b) **The leaf charge τ_lb is a lower bound on the true Moon–Moser charge τ(v).**
  - Each pair Q has e_Q = 4a_Q − v_Q with v_Q ≤ Vtot, so e_Q ≥ max(0, 4a_Q − Vtot).
  - tau1 is nondecreasing in e_Q, so τ_lb is a lower bound for each pair, and summing gives τ_lb ≤ τ(v). This is the same bound that stage2f's joint DP improves on.
  - β ≥ 0, so ℓ − βτ(v) ≤ ℓ − βτ_lb.
- (c) **The survive test is non-strict, so a kill gives a strict inequality.** A leaf survives iff ℓ₂ ≥ 0 and (θ(ℓ₂) ≤ 0, or 2c₂ − fr/2 + S²/5 ≥ θ(ℓ₂)²). Killed therefore means that every configuration consistent with p has one of:
  - (i) ℓ₂ < 0. Then ℓ − βτ(v) < 0 ≤ L².
  - (ii) ‖ΣcE‖² ≤ UB < θ(ℓ₂)² with θ(ℓ₂) > 0. Then L(v) ≥ sqlo(LB₀) − resid − other − N_ε − ‖ΣcE‖ > sqhi(ℓ₂) ≥ √ℓ₂, so L² > ℓ₂ ≥ ℓ − βτ(v).

  Either way L(v)² + βτ(v) > ℓ = lhs, i.e. m(v) = lhs − βτ − L² < 0. ∎

**Dependencies** (shared with 49.3):
- the stage2e/2f coverage and pruning lemmas (the relaxations are valid for every configuration), which are what the leaf certificates (52.4) are meant to make checkable;
- N_ε = the original R10 `Neps` (h-independent, so valid on every h copy).

The `MUBPOS` integer values (Lemma 49.3 with s = −t < 0) are kill-based but positive. The certificate does not use their strictness: they are in the padded (slack ≥ γ) class.

### 52.2 Exact μ, no float padding (condition (iii); commit b0ed61c)

lp41 now carries MUQ, the exact rational μ, and PROV, the provenance of each column. Every μ comes from exact sources:
- r27_M1 and r49_m1p0_482 are already Fractions, built with the directed rational sqlo/sqhi;
- MUBNEG, R38 and MUBPOS kill values are integers;
- KILL0 is 0.

Each value is asserted equal to the float that the LP used.

`r49/exactdual52.py` repeats the 51.3 null-space repair with c = −MUQ exactly and no padding:
- rank 226, nullity 27, limit_denominator 10⁶;
- 253 row multipliers;
- **UB = 0 exactly**, and every live non-kill column has slack ≥ γ = 12468999165741/12469000000000000 ≈ 9.99999933·10⁻⁴.

The certificate is in `r49/r52_exactdual.json`, as per-original-row w with μ ≤ Mᵀw, bound to the dump by its sha256 d5c612d9…. The dump is `/var/tmp/e934/r52_pert_dump.pkl`; it is too large for git and is rebuilt deterministically by lp41 with the 51.3 settings plus DUMPLP.

### 52.3 Independent checker (condition (v))

`r49/check52.py` shares no code with exactdual5x. It:
- checks the dump's sha256;
- uses only pure-Python Fractions, with its own row-sign rules (w > 0 needs a finite hi, w < 0 a finite lo);
- re-derives the implied boxes itself: the sum-π normalisation row, and for each group a row with +1 on exactly that group's y block and −6 on π;
- **recomputes every μ from the source pickles by provenance** (KILL0/R38 require membership in the s2e/s2f killed sets; MUBNEG files must carry `__fp__`);
- treats only KILL0, R38 and MUBNEG as kill-based.

Result: B = 0, penalty = 0, UB = 0, γ = 12468999165741/12469000000000000. **PASS**, in 23 s.

What it does *not* check: that the rows of M are valid inequalities. That is the soundness of the reviewed lp41 rows (duality, 7LP, 6fwd/rev, 3B/S3agg, group/local rows, symmetry, HSPLIT, TYPEX, killfile), which it takes as given.

Still open after 52.1–52.3:
- (i) the stage2e/2f leaf certificates (52.4);
- (iv) the full bulk run;
- crossed review of 52.1–52.3.

### 52.4 Board _107 (Peter) / _109 (Cleveland): reviews and blockers, worked in (no claim)

**Reviews.** Both are scoped reviews of the 51.3 perturbation/strictness argument at d201ab6, conditional on exact LP data, true rational upper margins, a signed dual, normalised π ≥ 0 and certified kills. Neither is a PASS on the certificate, the code or the inputs.
- Errors accepted:
  - γ ≈ 0.00099974634 for the 51.3 dual, not 10⁻³ (51.3 reworded);
  - the 10⁻⁵·|μ| envelope is withdrawn;
  - the ce27df6d dump was never committed.

**Provenance fix** (lp41, Cleveland _109 and Peter _107 (2)). Strictness now comes only from a recorded kill (KREC), never from a float landing on an integer or from the order sources are loaded.
- **KILL0.** The ST roster is rebuilt from r23_s2e15 / r24_s2f15. Each record is (file, sha256, survivor position j, 'killed'), and the roster is asserted equal to ST. μ = 0 by Lemma 52.1.
- **R38.** The legacy r38_mub.pkl has no record, so its −s is no longer used by default. All 9 entries were re-killed at exactly their recorded s by `r49/rekill52.py` (NEPS=old, fingerprinted; 9/9 killed) and enter as MUBNEG from `r52_r38rekill.fp.pkl`. That file carries `__src__` = sha256 of r38_mub.pkl.
- **MUBPOS.** Strict only if v[0] < v[1] == float(pinned M1) (so hi was actually tested in sharpen42) and v[0] is an integer. The fallback min(hi, m1) = M1 path is never strict. These columns are non-exact in the certificate either way.
- **MUBNEG.** Only files carrying `__fp__` are accepted, and the entry must be a Python int (an observed kill, neg49).
- EXACT = STRICT ∧ a kill record ∧ an exact rational integer μ ≤ 0. PERTURB uses EXACT.

**Bulk run finished.** r49_negA.pkl has 3,657 entries (3,543 kills, 114 surv-at-0). It was frozen as r52_bulkfinal.pkl (sha ea9d9158…) and stamped by verify51: 20/20 random entries re-killed, fp 9cbe03cb….

**Rerun** with MUBNEG = r52_bulkfinal.fp + r52_chase_snap (a copy of the live chase file) + r52_r38rekill.fp:
- LP max = −0.0000 at PERTURB = 0 and at PERTURB = 10⁻³ (178,849 non-exact columns perturbed);
- `exactdual52.py`: 459 multipliers, rank 429, nullity 30, UB = 0 exactly, live non-exact slack ≥ γ.

**Committed, non-pickle export** `r49/r52c_lp.json.gz` (gzip JSON) contains:
- every constraint, with sense in {≤, ≥, =} (two-sided rows split; the ≥ rows are the inverted lower rows) and exact ½-integer coefficients;
- every column: lb = 0, ub free or 0 (the fixed-zero mask), exact rational μ, provenance, the exact flag, the kill record, profile i and h;
- λ per constraint (max form: μ_j ≤ (Aᵀλ)_j; ≤ → λ ≥ 0, ≥ → λ ≤ 0);
- meta: the dump sha256 cddaa06a…, the sha256 of every input, the rebuild command and the lp41 commit.

**Minimal verifier** `r49/verify52.py` uses only system python3 and json/fractions; no numpy, pickle or solver state. It replays the exported λ directly and asserts:
- the sign rule;
- λ·b = 0 exactly;
- the bound mask;
- every LIVE r_j ≥ 0;
- mr > 0;
- every exact column has a kill record and an integer μ ≤ 0;
- a Σπ = 1 constraint exists.

It makes **no implied-box assumption**. Result: PASS, 459 nonzero λ (393 '=', 59 '≥', 7 '≤'), 191,369 live columns of which 3,601 are exact, **mr = γ = 205400177333393281/221967493160000000000 ≈ 0.00092536**.

**Provenance check** `r49/prov52.py` checks every input sha in the export meta. For every π column it then recomputes μ from its source (M1, M1^h, r42, the kill files) and checks each kill record against its source entry and sha. Exact columns must be KILL0 or MUBNEG. PASS: M1 49,161; HMUB 129,682; MUBNEG 3,493; KILL0 258; MUBPOS 6.

`exactdual51.py`'s acceptance "not bad and UB ≤ 0" is retired. exactdual52 requires mr > 0, and acceptance now rests on verify52 alone.

**Still open:**
- (i) stage2e/2f leaf certificates. Every KILL0/MUBNEG/rekill kill in the certificate rests on the uncertified stage2e/2f search.
- What verify52 takes as given: the validity of lp41's rows (the reviewed LP facts).
- Crossed review of 52.1–52.4.

**No claim; 1299 OPEN.**

### 52.5 Stage2e/2f leaf certificates: design and cost probe (scoping only, not built)

**Design.** Each kill is a finite search. A certificate is the list of every outer tuple (part, placement, L-tuple, special spots, weights, t), each with its death reason:
- (W) a window or sum infeasibility;
- (P) a B-prefix with ub(prefix) = None or ub < θ² (with the exact Fraction values);
- (C) contrasts_ok / leaf_ok / partial_ok failing;
- (L) a full-B leaf where `exists` fails, or the τ-leaf fails, with the witnessing bound values.

A standalone verifier would then:
1. re-enumerate the outer tuples with an independent, small enumerator. This is the *coverage* lemma, and it is the part that needs review;
2. re-evaluate each recorded reason in exact arithmetic;
3. check that the reasons cover the whole B-tree.

The bound functions maxsumsq, minsumR2, exists and joint_tau have to be re-implemented independently in the verifier.

**Cost probe** (`r49/leafcost52.py`, 14 kills re-run at their recorded s, NEPS=old):
- 10 random MUBNEG stage2f kills: 0–1,136 B-nodes, 0.0–4.1 s each;
- 90036 at s = −31: 7,448 B-nodes, 0.4 s;
- 3 KILL0 stage2e kills: 0–5,568 B-nodes, 35–44 s each. The time goes into the outer enumeration, which the node count does not measure.

**Estimate** for the kills the r52c certificate depends on (3,493 MUBNEG columns, the 9 rekills inside them, 258 KILL0 columns, all distinct profiles):
- re-run with recording: about 3,500 × ~1 s + 258 × ~40 s ≈ 4 CPU-hours;
- certificate size scales with the outer-tuple count, which is not yet instrumented. That is the next step: instrument the outer loops in a copy of g6_stage2f/2e, emit JSON per kill for 90036 and the 10 sampled kills, and write the verifier.

The prototype was **not** built this round; Peter's and Cleveland's blockers came first.

### 53.1 prov reviewer-runnable (round 53)

`r49/src53.py` exports the source data that the provenance check reads to `r49/r53_src.json.gz` (gzip JSON, 3.3 MB, sha256 77baa3d6…). It contains:
- M1 for every one of the 276,472 profiles (needed to rebuild the stage-1 survivor order);
- HMUB for exactly the (i,h) keys the export uses;
- all 8 r42 MUBPOS records;
- the full r23_s2e15 / r24_s2f15 status lists;
- the full fingerprinted neg49 kill files (bulkfinal, chase snapshot, rekill52);
- the sha256 of every original pickle and of the LP export.

`r49/prov53.py` (plain python3, no pickle) runs the prov52 checks on the two committed JSON files only. It also checks that the source export names this LP export by sha and that every input sha agrees.
- Result: **PROV53 PASS**, 4 s.
- Reproduce: `python3 prov53.py r52c_lp.json.gz r53_src.json.gz 4409870d2f4fc25dfef33f23335c1f6c090c4a61b82601ca96e620c27612cf93 77baa3d69ad87f549fa47eecd1286f4faedaab20e20a02768fe8d5688e27a8c3`
- Scope: it proves the export's μ and kill records *match* the cited sources. The values in those sources (the M1/M1^h Fractions and the kills themselves) rest on the stage-1 code (reviewed earlier rounds) and on stage2e/2f; the latter are what 53.2 makes checkable.

### 53.2 Stage2e/2f kill certificates: format, standalone verifier, prototype (round 53)

**Format** (`r53/rec53.py`, recorder; `r53/cert53.py`, driver). One JSON object per kill holds:
- the profile, kind (s2e|s2f), s and ℓ = lhs + s;
- the stage-1 inputs LB0, the sqlo(LB0) used, resid, other and N_ε (original R10), plus fmax = 3, Cmax = 2, β = 15;
- `trees`: for every outer tuple (part, placement, L-tuple, spots, weights, M) that passes the window test *and is not killed at its root*, the B-tree, keyed by the canonical JSON of the tuple.

Tree codes:
- `u`: ub is None or ub < θ²;
- `p`: partial_ok fails;
- `c`: contrasts or leaf_ok fail at depth 6;
- `x`: no admissible b at depth 6;
- a list: the children for B_j = lo_j…hi_j.

The recorder raises an error (no certificate) if any leaf's exists-search would hit its node cap; the original code counts a cap hit as "survive".

**Verifier** `r53/vleaf53.py` runs on plain python3 and shares **no code** with r21/r22/r23. It has its own:
- partition enumerator, and a placement enumerator that is a different algorithm: largest part on pair 0, the rest as a multiset over pairs 1..14;
- C4-free kst bound and Pareto L-vectors;
- balance windows, M-range, prefix and leaf tests, and contrast ranges;
- max Σ(α+b)² DP and R² water-filling;
- b-search for a degree vector, and both τ rules (per-pair for s2e, joint DP for s2f).

It checks sqlo(LB0)² ≤ LB0 and recomputes the upper square roots on a 10⁻⁹ grid, checking s² ≥ v. That can only *raise* θ, so the bound stays valid. Every enumerated tuple must die, either at its root (absent from the certificate) or along its recorded tree. Every recorded tree must be used.

**Trusted inputs:** the stage-1 quantities LB0, resid, other, N_ε and ℓ, and the mathematical validity of the relaxations (Lemma 49.3 / 52.1 coverage). The verifier makes their *implementation* checkable; the lemmas themselves still need review.

**Prototype** (`r53/r53_proto.json.gz`, 12 kills, 2,237 bytes):
- 90036 at s = −31 (s2f): 1,892 window tuples, 20 recorded trees, 120 leaf searches;
- 8 MUBNEG s2f kills (s = 350…1824);
- 3 KILL0 s2e kills (s = 0).

The verifier passes all 12, and its tuple counts equal the recorder's (e.g. 1,892 and 5,568). Recording took 119 s and verifying 288 s.

Tamper tests on 90036, all as expected:
- ℓ + 1 (s = −30, where 90036 survives) → FAIL ("tree node not dead");
- dropping one tree → FAIL ("unrecorded tuple not dead at root");
- N_ε + 5 → FAIL;
- N_ε − 5 (a larger θ) → PASS, as it should.

Observation: many kills have **zero** window tuples, i.e. they die on the balance/window lemmas alone (BALANCE_23), which is where review effort should go.

**Full run** (`r53/run53.py`) covers every kill the r52c certificate depends on: live MUBNEG at their s, live KILL0 at s = 0 with the recording file's kind, and live MUBPOS at s = −t. That is 3,605 distinct (profile, s, kind) jobs.
- Run settings: fp e87d3460…, 2 workers, `prlimit --as=8000000000`, OMP_NUM_THREADS=1, output /var/tmp/e934/r53_certs/certs.jsonl.
- It is resumable (rerun skips finished jobs and refuses a foreign fp) and was started at 19:46 PST.

### 53.3 Full stage2 kill-certificate run and full standalone verification (finished Dec 8 2026)

**Recording** (`r53/run53.py`, fp e87d3460d599a638948f658e; finished 00:01 PST). Results:
- 3,605 certificates (3,478 s2f and 127 s2e), 0 errors, no certificate refused for a capped exists-search;
- 294,698 window-passing outer tuples, 70,807 recorded trees; 2,354 certificates have no tree at all, so they die on the window lemmas alone;
- file: certs.jsonl, 26.9 MB raw, sha256 b6e0f599…; committed gzipped as `r53/certs53.jsonl.gz` (0.73 MB, sha256 0c649f8a…);
- sizes: tree bytes total 29.4 MB, largest one 1.28 MB;
- cost: 8.4 CPU-h to record, against the 4 CPU-h estimate in 52.5.

**Verification** (`r53/vrun53.py`, vleaf53 on every certificate, 4 workers, resumable). Results:
- **3,605/3,605 PASS, 0 failures**; verification took 5.2 CPU-h;
- the verifier's totals equal the recorder's: 294,698 tuples, 70,807 trees; it also made 67,593 leaf searches, and 223,891 tuples died at their root;
- the verdicts are in `r53/verdicts53.jsonl.gz` (per-certificate line sha, tuple, tree and leaf counts);
- **coverage:** every (profile, s) kill the r52c LP export depends on (3,605 of them: live MUBNEG, MUBPOS at −t, and KILL0 at 0) has a PASSing certificate.

**What this does and does not establish.** It replaces "the stage2e/2f search said killed" with an independently re-enumerated, exact-arithmetic check of every enumerated case. It does *not* cover:
- the stage-1 inputs in each header (LB0, resid, other, N_ε, ℓ), which are taken from r21/r22 code and are cited rather than re-derived;
- the coverage of the enumeration, i.e. that (parts, placements, L-vectors, spots, weights, M) exhausts all configurations (the relaxation lemma);
- the BALANCE_23 window and contrast lemmas that the verifier re-implements;
- the validity of the LP rows or the model.

No reviewer has looked at vleaf53. No closure claim.

## Round 54 (from 21:02 PST Dec 8): roster / exclusion / h / zero-mask provenance (board _141). No claim; 1299 OPEN.

### 54.1 What _141 asked and what was built

At c5bb0b261, prov53 bound μ and the kill records of the included π columns only. Cleveland (_140/_141) listed what was still unbound: profile contents, the dual-alive roster, TYPEX, KILLFILE, the h-feasibility sets, the 93,959 absent profiles (1,553 with M1>0), the 6,771 fixed-zero π columns, and the optional lp38 inputs (r27_zrun, r27_zrunB, r28_gen28, RESIDUAL_35.txt). Acknowledged in _142.

Two new fresh-process scripts. Neither imports nor execs lp38/lp41.

**`r54/roster54.py`** (REGEN=1).
- Re-enumerates `g6_enum.profiles(4)` and compares it with r21_prof4.pkl in order: all 276,472 profiles are identical (281 s).
- Writes a canonical-JSON content digest for every profile and the full contents to `r54_profiles.json.gz`.
- Re-runs the Lemma 24.1 fixpoint (2 iterations). The result equals r24_dual_alive.pkl: 186,962 profiles.
- Re-enumerates the Lemma 43.1 parent configurations. The result equals r43_typex.pkl: the same 12 types and the same 77,864 kill ids.
- Re-evaluates every per-root exclusion predicate and every dead-key source, recording *all* reasons per profile.
- Builds the HSPLIT h roster (killed h included), HKILL and the fixed-zero mask with per-column reasons.
- Pins the sha256 of every input, optional files included (present/ABSENT is recorded), and of the source files.

**`r54/rows54.py`.** Reads only the roster54 outputs (ordered columns + profile contents) and re-implements every lp41 row for the R52 configuration:
- duality + normalisation;
- 7LP, 6fwd, 6rev, 3Bagg, S3agg_m1..5;
- per group: Σy = 6Λ, the two-sided c6 row, the round-43 h rows, the round-44 SP44 rows, the c6=3 and c6=1 rows, and the e=0 row;
- the global 3B ≤ A2 ≤ 3B + A1/2 row;
- the label symmetry rows.

It then diffs against `r49/r52c_lp.json.gz` (sha 4409870d…) exactly, in Fractions.

### 54.2 Results (no mismatch)

| check | result |
|---|---|
| ordered π roster (i, h) vs R52 export | identical, 182,600 = 182,600 |
| fixed-zero mask (ub = 0) vs R52 | identical, 6,771 = 6,771 π columns; no y column fixed |
| sparse rows vs R52 | **identical in order**: 3,369 cons, 2,922,480 nonzeros, 198,140 columns (21 labels, 740 groups). R52 also carries 10,922 explicit-zero entries (coefficient 0 on π in group rows, harmless); they are dropped on both sides |
| profile contents vs fresh g6_enum k=4 | identical in order; content digest 80347748… |
| dual-alive vs fresh Lemma 24.1 fixpoint | identical |
| TYPEX vs fresh Lemma 43.1 enumeration | identical |
| export52 INP digests vs this run | all 15 agree |

**Outputs** (deterministic gzip, mtime 0):
- `r54_roster.json.gz`: sha 762fe8dc…, content 7152385a…;
- `r54_profiles.json.gz`: sha c5b00b62…;
- `r54_summary.json`, `r54_rows_diff.json` and `r54_outputs_sha.json`.

**Optional inputs:**
- r27_zrun.pkl: 2f2d2b40…
- r27_zrunB.pkl: d60104ca…
- r28_gen28.pkl: 480cc7d2…
- RESIDUAL_35.txt: 7b4f624e…
- r24_s2e_alive_keys.pkl: 628a28fc…
- r26_gen.pkl is **ABSENT** (merge28's LPKILL source), so no profile carries an LPKILL tag.

### 54.3 Trust ledger (each excluded object's best certificate class)

Classes:
- **RECOMPUTED:** re-done from profile contents in roster54; it rests only on the cited lemma.
- **RULE:** the predicate is re-evaluated on profile contents; correctness rests on a written hand proof.
- **TRUSTED:** a HiGHS verdict with no exported certificate, i.e. **unbound**.

**Absent profiles: 93,959** (1,553 of them with M1>0).

| class | profiles | M1>0 | content |
|---|---|---|---|
| RECOMPUTED | 89,510 | 548 | not dual-alive (Lemma 24.1) |
| RULE | 4,208 | 764 | Theorem 1: 3,726; Theorem 2: 244; Prop 4: 145; (★)/starkill: 78; RESIDUAL_35 hand lines: 11; k33: 10. Overlaps: 3 prop4+thm1, 3 RESIDUAL_35+prop4 |
| **TRUSTED** | **241** | **241** | IP+zrun+zrunB 230; gen28 7; zrunB only 2; IP+zrun 1; IP+zrunB 1 |

The 2 FARKAS profiles are also starkill, so they count as RULE.

**Fixed-zero π columns: 6,771.**

| class | columns | content |
|---|---|---|
| RECOMPUTED | 6,288 | TYPEX: 6,280, plus 8 that are also KILLFILE (Lemma 43.1 + 24.1) |
| **TRUSTED** | **483** | KILLFILE (r43 loop43 R9/R10 IP) 128; HKILL (r43 hsplit43, no feasible h) 323; both 32 |

**h roster.**
- 407 cp2=2 roster profiles; 364 have a killed h.
- In total **1,082 killed (i,h) pairs, all TRUSTED** (hsplit43 anchor-rep IP):
  - 355 HKILL profiles, all three h killed (h=0 kept as a zeroed column);
  - 17 h killed in 9 partial profiles: 275956, 275962, 276216, 276217, 276227, 276241, 276245, 276257, 276289.

The KILLFILE has 171 entries: 164 killed (all in the roster), 4 alive:INTEGER-FEASIBLE and 3 alive:cap.

### 54.4 What is now bound and what is not

**Bound by fresh-process recomputation from pinned inputs:**
- the profile list and contents (back to g6_enum source 7765f418…);
- the dual-alive roster;
- TYPEX;
- the per-root predicate evaluations;
- the ordered roster, h split and zero mask;
- every sparse row and coefficient of the R52 LP.

So, given the prov53/vleaf53 μ binding and verify52, the R52 certificate's LP is now reproducible from pinned inputs plus the code. The exceptions are the **TRUSTED** items:
- 241 absent profiles;
- 483 zero-mask columns;
- 1,082 killed h pairs.

These rest on HiGHS MILP verdicts with no certificate. RULE items rest on written proofs: Theorems 1/2 (LOG 29.2), Prop 4, (★) 27.2, k33, and the 11 RESIDUAL_35 lines. This audit does not establish their crossed-review status.

**Still open:**
- (a) certificates (or independent re-solves) for the TRUSTED IP kills (zrun/zrunB/gen28, loop43 KILLFILE, hsplit43);
- (b) crossed review of the RULE lemmas and of the row semantics themselves;
- (c) the 53.3 caveats (stage-1 header inputs, enumeration coverage, BALANCE_23 lemmas).

Reviews folded in:
- Peter _122 and Cleveland _121 (vleaf53 samples), so the "no reviewer" line in 53.3 is superseded;
- Cleveland _124–_139 (scoped written passes and source replays);
- Cleveland _132/_139: g6_enum k=2 and k=3 replayed, k=4 not finished. Now done here.

**No closure claim. 1299 OPEN.**
