# #934, t = 3: the spectral route. Dimension bound (PROVED); robust Krein: first-order (Θ(1)) robust test FOUND by Neon E934-4 and verified, reducing (3/2 − c)Δ³ to one named statistical hypothesis; cluster-repair audit
(DRAFT 2026-12-05. My derivations. Independent AI review: neon/E934_4.md if present. Not peer reviewed.)

## 1. Cluster-lemma repair (E934-3): verified, with one detail made explicit
I re-derived Neon's iteration |Y_m| ≥ Δ²/4 + |Y'_{m−1}|/2 − o(Δ²). Here Y_m = {x ∈ B(v) : |S(x)△S(c)| ≤ 4mηj}, Y'_{m−1} = Y_{m−1} ∩ B_good, Y_0 = {c} with c good, and k = 3.
- Bookkeeping, for each good a ∈ Y'_{m−1}:
  #(H-2-walks from a into Y_m ∖ {a}) − coinc(a) − tri(a) ≤ |Y_m| − 1.
  - Balanced in-layer 2-walks land in Y_m (drift ≤ 4ηj per 2 steps), and there are (1/4 − o(1))Δ² of them.
  - coinc(a) = O(ε′^{1/3})Δ² by Theorem G and E934-2(b). tri(a) ≤ 2latG_1(a) = O(ε′)Δ².
- DETAIL (implicit in E934-3's "kη → 0"): the up-walk Cauchy–Schwarz must use only up-neighbours u ∈ N_2(v, S(c)), i.e. w(u) = 1 with origin in S(c).
  - The union over a ∈ Y′ of the extra origins S(a) ∖ S(c) is not small, so the unrestricted set U of up-neighbours can be large.
  - With the restriction: |N_2(v,S(c))| ≤ (1/2+η)jΔ'. [Corrected after E934-4: my first version subtracted coinc(a), which is a global O(ε'^{1/3})Δ² count and has the wrong scale.]
    Let n_a(i) be the number of w=1 up-neighbours of a with origin u_i. Then Σ_i (n_a(i)−1)⁺ ≤ w(a) − |S(a)| ≤ 2ηj (S7), and |S(a)∖S(c)| ≤ (2m−1)ηj.
    So a has ≥ (1/2 − (2m+4)η)j H-edges into N_2(v,S(c)). Cauchy–Schwarz then gives ≥ (1 − O(mη))|Y'|²/2 − O(|Y'|Δ) walks inside Y_m.
  - Also from E934-4: tri(a) ≤ 2latG_1(a) + ζΔ² (triangles through R_1(a)). B_good needs a second Markov step (on Σ_a Σ_{b ~bal a} e(b) ≤ Δ Σ e), plus intersection with C;
    the bad-set size is the same order.
- Bad set B(v) ∖ B_good: Markov on Σ_b e(b) with e(b) := ((1/2−η)j − bal(b))⁺, where Σ e = O(η + ε/η²)Δ³ by S2, S5 and S6. This gives |bad| = O(√(η + ε/η²))Δ² = o(Δ²).
- Conclusion (as in E934-3): with k = 3 and kη → 0, every good centre has ≥ (7/16 − o(1))Δ² vertices within type-distance 12ηj. Since 5·7/16 > 2 + O(η) ≥ |B(v)|/Δ²,
  any 24ηj-separated set of good centres has ≤ 4 elements.
- Exact finite audit (cluster_audit.py): (I1) the bookkeeping inequality and (I2) the Cauchy–Schwarz step, for every centre and several radius pairs on O4 (5 roots), Witt (40 centres),
  and 200 random t=3 instances: 2,020 checks, NO VIOLATION. Caveat: (I2) was audited with the unrestricted U, so the restricted-U step is checked by hand only. PG(2,q) has no A′ (every level-3 vertex has w = j). The o(1) estimates are hand-derived, not machine-checked.
- Status: RECORDED as a conditional-free structural lemma (given Theorem G). It gives no bound below 3/2.

## 2. Theorem D (dimension bound): PROVED
Setting: |E(H)| ≥ (3/2 − ε)Δ³, ζ = ε^{2/3}. Let C = {x ∈ V(H) : deg_H x ≥ (1−ζ)Δ} (the good vertices of Theorem G), G′ = G[C], A = A(G′), N = |C|.
**Claim.** For every α > 0 with α²Δ² − Δ − ρΔ² > 0 (guard added after E934-4; automatic for fixed α, ε → 0), #{eigenvalues θ of A : |θ| ≥ αΔ} ≤ NΔ(Δ−1) / (α²Δ² − Δ − ρΔ²)², where ρΔ² := max_{x∈C} r(x) and
r(x) := Σ_{y≠x, A²(x,y)≥2} A²(x,y). Moreover N ≤ (3 + o(1))Δ² and ρ = O(ε^{1/9} + ζ) = o(1). Hence **#{|θ| ≥ αΔ} ≤ 3/α⁴ + o(1)**; for example ≤ 48 + o(1) for α = 1/2.
(The formal array has 33 such eigenvalues: Δ, plus θ_3 ≈ −Δ/2 − 1 with multiplicity → 32.)
Proof.
- Write A² − Diag(deg) = U + M′. Here U_{xy} = 1[A²_{xy} = 1] and M′_{xy} = A²_{xy}1[A²_{xy} ≥ 2], both off-diagonal; this is an exact identity.
- Take an orthonormal eigenbasis u_1, …, u_m for the eigenvalues |θ_i| ≥ αΔ. Then ‖(A² − Diag(deg))u_i‖ = ‖(θ_i² − deg)u_i‖ ≥ θ_i² − Δ.
- ‖M′‖_op ≤ max row sum = ρΔ² (Schur test; M′ is symmetric and nonnegative), so ‖U u_i‖ ≥ α²Δ² − Δ − ρΔ².
- Σ_i ‖U u_i‖² = tr(U P U^T) ≤ ‖U‖_F² ≤ Σ_x Σ_{z∼x}(deg z − 1) ≤ NΔ(Δ−1). ∎ (This is Neon's E934-2 route, with its two inputs now proved.)
- Input ρ = o(1): G′ is a subgraph, so its common-neighbour counts are at most those in G. For good x, split the common neighbours of x and y into those in N_H(x) and the rest:
  r(x) ≤ 2(Δ − deg_H x)Δ + 2latG_1(x) + Σ_{z∈A_2(x), w(z)≥2} w(z) ≤ (2ζ + O(ε′) + O(ε′^{1/3}))Δ².
  Here Lemma S holds at x by Theorem G (S6′ plus the E934-2(b) double count).
- Input N ≤ (3 + o(1))Δ²: N ≤ |V(H)| ≤ |C_0| + O(ε)Δ² (Lemma DS). And |C_0| ≤ |A_{≤2}(v)| + |B(v)| + |A′_≥ ∖ B| ≤ Δ² + 2Δ²/(1−2η) + O(η + ε/η²)Δ² + O(Δ).
- Numerical checks (spectral_tests.py, exact spectra), as #{|θ| ≥ αΔ} vs the bound at α = 1/2, 3/4, 1:
  O4: 21/–, 7/16.8, 1/2.9 (at α = 1/2 the denominator is ≤ 0 for Δ = 4). Witt: 23/62.5, 1/8.5, 1/2.4 (Witt has θ = −8 ≈ −Δ/2 with multiplicity 22). PG(2,q): 2 vs ≤ 206.7/9.2/2.1.
  All are consistent.
- What it does NOT give: no upper bound on λ_2 below Δ/4 (up to 48 eigenvalues of size Ω(Δ) are allowed), no delocalization, and no Gram structure of the eigenvectors.

## 3. Robust Krein. My Δ^{−1/2} 'barrier' was WRONG for general tests (Neon E934-4, verified); first-order robust test
**Retraction.** In my first draft I claimed every PSD test needs precision Δ^{−1/2}. That is false.
- The distance-Gram test with φ = u_2 really does need Δ^{−1/2} precision (krein_robust.py: R = 0.035, 0.053, 0.043, 0.027, 0.015 at Δ = 16…4096; Neon reproduced these).
- My spectral-weight argument missed the h′(0) term. For Δ-independent h, h(θ_{1,2}/Δ) = h(0) ± h′(0)Δ^{−1/2} + O(1/Δ), and m_1q^1_33 − m_2q^2_33 ~ 288√Δ.
  So lim n·tr((E_3∘E_3)h(A/Δ)) = Φ(h) := 32h(1) + 128h(−1/2) + 864h(0) + 288h′(0), with no Δ^{−1/2} loss.
  Checked with pk.krein: masses (31.97, 9631.98, −8769.39, 127.44) at Δ = 4096; Φ_Δ(h) = −32.47 at Δ = 256 and −35.77 at Δ = 4096, tending to −36.
**Test K4 (Neon E934-4; independently re-implemented in k4_verify.py, exact rationals):**
- Define h(u) = (1−u²)(u−1/4)² ≥ 0 on [−1,1], M = h(A/Δ) ⪰ 0 for any graph of max degree ≤ Δ, ψ(d) = (−1/2)^d (d ≤ 3, else 0), and G_ψ(v,w) = Σ_x ψ(d(v,x))ψ(d(w,x)).
  Then K4 = Σ_{v,w} G_ψ(v,w)² M(v,w) = Σ_{j≤4} c_jΔ^{−j} Σ_{v,w} G_ψ(v,w)²(A^j)_{vw} ≥ 0 in EVERY graph, with c = (1/16, −1/2, 15/16, 1/2, −1).
- Formal array, K4/(nΔ⁴): +3.56e−4 (Δ=8), −2.47e−5 (16), −2.38e−4 (64), −2.91e−4 (256), −3.04e−4 (1024), −3.079e−4 (4096), −3.087e−4 (16384), tending to −81/262144.
- Robustness ratios: |K4| / (the same sum with |c_j|) → 0.120 (walk-weighted). With |ψψ| inside G as well, |K4| / that sum = 0.0111, 0.0139, 0.0145, 0.0147, 0.01474 at Δ = 64 … 16384, tending to 81/5491 ≈ 0.01475.
  These are Δ-INDEPENDENT. G_ψ(h)/G_|ψ|(h) → (1, −3/5, 3/11, −1/7): no cancellation.
- Real graphs (K4 must be ≥ 0), as K4/(nΔ⁴): O4 2.08e−3, PG(2,3) 9.48e−4, PG(2,5) 2.90e−4, PG(2,7) 1.56e−4, Witt 1.75e−4. All positive, as they must be (k4_verify.log).
- Neon's two further claims, VERIFIED in round D (neon_claims_verify.py):
  - Minimum degree 4. Analytically: Φ((1−u)(u−a)²) = 48(4a−1)², Φ((1+u)(u−a)²) = 80(4a−1)², Φ(1±u) = 768/1280 and Φ(1−u²) = 960, so by Markov–Lukács every degree ≤ 3 polynomial h ≥ 0 has Φ(h) ≥ 0. Also checked against the exact spectral sums at Δ = 65536.
  - Φ(A_−/Δ) → −80: −49.6, −72.2, −78.0 at Δ = 256, 4096, 65536, converging like Δ^{−1/2}.
  - Caveat: A_− is not a polynomial in A, so its statistics are not local walk counts and it cannot be used in the local stability chain. A larger |Φ| does not by itself widen the usable tolerance.
- The best degree-4 test for the per-root first-order form is h ∝ (1−u²)(u−0.187)², with tolerance 0.1345 vs 0.120 for Neon's h (k4_optimize.py).

**Conditional Theorem K′ (the missing hypothesis, now at constant precision).** Let H be a t=3 configuration with |E(H)| ≥ (3/2 − ε)Δ³, let C be its core (Theorem G), and let G be the distance graph on C.
Define the statistics T_j := Σ_{v,w∈C} G_ψ(v,w)²(A^j)_{vw} (j = 0, …, 4) and their formal values T_j^f = n Σ_h k_h G_ψ(h)² W_j(h).
- Hypothesis (PP′_τ): Σ_j |c_j|Δ^{−j}|T_j − T_j^f| ≤ τ Σ_j |c_j|Δ^{−j}T_j^{f,abs}.
- If (PP′_τ) holds with τ < 81/5491 − o(1) ≈ 0.0147, then K4 < 0, a contradiction.
- Hence: if ε-near-extremality implied (PP′_τ) with τ ≤ κε^a, then |E(H)| ≤ (3/2 − c)Δ³ for all large Δ, with the explicit constant c = (0.0147/κ)^{1/a}.
So the obstruction is no longer a precision barrier. The open step is a FIRST-ORDER stability statement for these 4-point statistics.
- Spelled out: T_j = Σ_{x,y,v,w} ψ(vx)ψ(wx)ψ(vy)ψ(wy)(A^j)_{vw}, i.e. counts of configurations (x, y, v, w-walk) with all distances ≤ 3.
- Lemma S and Theorem G control only rooted local layer structure (2-point at scale ≤ 2 plus types). The dominant terms need N_22, N_23, N_33 for pairs at distance 2 and 3 to relative accuracy ~1%,
  which is information about 3-point distance profiles at scale 3 that none of our lemmas yet provides.
- Round D (T_STABILITY.md, independently AI-verified, not peer reviewed): a proof that local stability does give a per-root version of (PP′_τ) (Lemma P: L¹ concentration of N_22 from rooted counts).
  This yields |E(H)| ≤ (3/2 − 10⁻³⁶)Δ³ (ζ = ε^{0.832}; 10⁻⁴⁴ with ζ = ε^{2/3}). Independent verification: verify/VERDICT.md, VERDICT2.md.

## Bottom line
- Verified: the cluster repair (restricted-U detail plus the E934-4 scale fix) and Theorem D (≤ 3/α⁴ + o(1) eigenvalues of size ≥ αΔ).
- Robust Krein: my claimed Δ^{−1/2} barrier is RETRACTED. Neon's degree-4 test K4 is first-order robust (threshold ≈ 1.47%, verified exactly). This reduces |E(H)| ≤ (3/2 − c)Δ³
  to the single hypothesis (PP′_τ): constant-accuracy stability of five 4-point distance/walk statistics on the core. That hypothesis is open.
