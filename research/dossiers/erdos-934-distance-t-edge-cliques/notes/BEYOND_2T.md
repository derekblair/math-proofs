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
