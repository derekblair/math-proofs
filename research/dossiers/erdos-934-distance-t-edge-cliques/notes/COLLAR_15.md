# COLLAR_15: the deficit collar of M-rep. Graph-theoretic constraints, and a scaling no-go (round 15, part 1)

Setting and notation: LATERAL_2T §0 and NEON_E934_23 §1.2.
- H is a t-strong clique with |E(H)| ≥ (3/2 − ε)Δ^t, and S = V(H).
- For a root u: j = deg_H u, ζ_u = 1 − j/Δ, and R₁(u) = N_G(u) ∖ N_H(u).
- A_k(u) is the set of vertices at distance k with at least one u-geodesic starting with an H-edge. R_k(u) is the set of vertices at distance k all of whose u-geodesics start in R₁(u).
- Heavy_u := {y ∈ A_t(u): S_u(y) = N_H(u)}, and e_{R,Rt}(u) := |E_H(R_{t−1}(u) ∩ S, R_t(u) ∩ S)|.

Labels: PROVED / HEURISTIC / CONJECTURE. The parent (me) proves; agy (neon24) reviews (R2).

## 0. What the collar needs (from NEON_E934_23 Prop 1.1, restated)
Prop 1.1(1) gives
Σ_{A_t^S} δ_u² ≤ −Σ_{A_t^S} r_uδ_u + (j/2)e_{R,Rt} + (1−ζ_u)(ε + ¼(1−ζ_u)(λ_C − b_R) + O(1/Δ))Δ^{t+1} + Σ(w−m)w.
Here r_u(x) = |N_H(x) ∩ R_{t−1}|, λ_C = O(tε), and b_R ≥ e_{R,Rt}/Δ^t.

So, beyond O(tε)Δ^{t+1}, there are exactly two ζ-linear channels:
- (C-R): (j/2)e_{R,Rt} − ¼(1−ζ)²b_RΔ^{t+1} ≤ (¼ + O(ζ))Δ·e_{R,Rt}.
- (C-leak): −Σ_{A_t^S} r_uδ_u ≤ (½+η₁)Δ·e_H(R_{t−1}, A_t^S), carried by H-edges from R_{t−1} into A_t landing on δ_u < 0.

M-rep uses (C-R) with e_{R,Rt} = ζ_uΔ^t (full saturation). Each channel is ≤ O(ζ_uΔ^{t+1}), since both e-terms are ≤ Δ|R_{t−1}| ≤ ζ_uΔ^t.

## 1. Closure lemma (PROVED)
**Lemma 15.1.** Let j ≥ 1, z' ∈ R_t(u) ∩ S, and z'y ∈ E(H). Then y ∈ R_{t−1}(u) or y ∈ Heavy_u. Consequently:
- (a) |Heavy_u| ≤ K_ωε'_uΔ^{t−1}/(1−ζ_u);
- (b) Σ_{z'∈R_t∩S}(1 − ζ_{z'})Δ ≤ e_{R,Rt} + Δ|Heavy_u|, hence |R_t ∩ S| ≤ ζ_uΔ^{t−1} + |Heavy_u| + Σ_S ζ;
- (c) Σ_S ζ ≤ (K₃ + K₅t)εΔ^{t−1} (Lemma DS).

*Proof.*
- **Step 1: d(z',x) ≥ t for every x ∈ N_H(u).** If d(z',x) ≤ t−1, then t = d(u,z') ≤ 1 + d(x,z') forces d(x,z') = t−1. Then u–x–…–z' is a geodesic starting with an H-edge, so z' ∈ A_t, a contradiction.
- **Step 2: apply the clique condition to (z'y, ux).** Since d(z',u) = t, some x-independent alternative is needed. Either d(y,u) ≤ t−1, or d(y,x) ≤ t−1 for every x ∈ N_H(u).
  - In the first case, y ~ z' forces d(y,u) = t−1. F1 (no G-edge A_{t−1}–R_t) gives y ∉ A_{t−1}, so y ∈ R_{t−1}.
  - In the second case, d(y,u) ≥ t and d(y,x) ≤ t−1 for all x give d(y,u) = t and S_u(y) = N_H(u), so y ∈ Heavy_u.
- **(a).** Every y ∈ Heavy_u has w_u(y) ≥ |S_u(y)| = j > (½+η₁)j, so y ∈ A_t ∖ B. Then j|Heavy_u| ≤ W(A_t∖B) = ωΔ^t ≤ K_ωε'_uΔ^t by Lemma A.
- **(b).** Sum deg_H(z') = (1−ζ_{z'})Δ over R_t ∩ S and use the dichotomy. ∎

**Lemma 15.1′ (geodesic interiors, PROVED).** Every interior vertex of a u-geodesic ending in R_k(u) lies in R(u).
*Proof.* If an interior vertex y were in A_i, then an A-geodesic to y, followed by the rest of the given geodesic, would be a u-geodesic to the endpoint starting with an H-edge. ∎

## 2. Coverage constraint (PROVED; it bounds channel (C-R) when R₁(u) ⊆ S)
**Lemma 15.2 (coverage).** For every H-edge ab, Y_{ab} := (Ball_{t−1}(a) ∪ Ball_{t−1}(b)) ∩ S is a vertex cover of H. Hence |E(H)| ≤ Δ|Y_{ab}|.
*Proof.* This is the clique condition, applied to ab and each other H-edge. ∎

Let I_u := N_{≤t−2}(u) ∪ ⋃_{k=1}^t R_k(u). For r ∈ R₁(u), let P_r be the fraction of the (Δ−1)^{t−1} virtual non-backtracking (NB) walks from r (first step ≠ u) that are "down-stay", i.e. r = y₁, …, y_t with y_k ∈ R_k(u). For a child c of r, let P_c be the analogous fraction of the (Δ−1)^{t−1} NB walks from c (first step ≠ r) that stay in R through depth t, i.e. after t−2 steps. By Lemma 15.1′, e_{R,Rt}(u) ≤ Σ_{r∈R₁}(Δ−1)^{t−1}P_r. Indeed, (geodesic u→z, edge zz') injects into down-stay walks.

**Theorem 15.3 (coverage bound on channel C-R, PROVED).** Suppose every r ∈ R₁(u) lies in S and every down-child c of r has rc ∈ E(H). Then
  avg_{r∈R₁} P_r ≤ ¼ + ½E₁ + ε + O(1/Δ),  where E₁ := 2ζ_u + 2K_ωε'_u/(1−ζ_u) + (K₃+K₅t)ε + 𝔇_u.
Here 𝔇_u is the walk-weighted deficit on R_t(u): (1/(ζ_uΔ²·Δ^{t−2}))Σ_{(r,c)}Σ_{walks c→z'} ζ_{z'}Δ. Hence:
- e_{R,Rt}(u) ≤ (¼ + ½E₁ + ε + O(1/Δ))ζ_uΔ^t;
- channel (C-R) ≤ (1/16 + O(E₁))ζ_uΔ^{t+1}, a fourfold improvement on M-rep's ¼ζ_u.

*Proof.* Fix r and a down-child c. Split Ball_{t−1}(r) ∪ Ball_{t−1}(c) into five parts:
- (i) I_u ∩ S;
- (ii) Heavy_u;
- (iii) non-H neighbours of R_t ∩ S;
- (iv) the remaining vertices of Ball(r);
- (v) the remaining vertices of Ball(c) ∖ Ball(r).

Bounding each part:
- **(i) and (ii).** Lemma 15.1(b,c) and |N_{≤t−2}(u)| = O(Δ^{t−2}) bound these together by E₁Δ^{t−1}, apart from the 𝔇_u term.
- **(iv) and (v): exit paths.** Every vertex of (iv)/(v) has a shortest path from r (resp. c) that leaves I_u ∪ Heavy_u at some first step s.
  - Counting exit prefixes times continuations gives |(iv)| ≤ (1+O(1/Δ))((Δ−1)^{t−1} − D_r), where D_r = P_r(Δ−1)^{t−1} counts the down-stay walks. Those walks never leave I_u: they end in R_t, which is inside I_u.
  - For c, a walk staying in R through depth t is at z' ∈ R_t after t−2 steps. Its last step goes to R_{t−1} (in I_u), to Heavy_u (part (ii)), or along a non-H edge (part (iii); this is the 𝔇_u term after averaging over c). So |(v)| ≤ (1+O(1/Δ))(Δ−1)^{t−1}(1 − P_c).

Applying Lemma 15.2: (3/2 − ε) ≤ E₁ + (2 − P_r − P_c)(1+O(1/Δ)).

Average over the down-children c of r. Since P_r = (1/(Δ−1))Σ_c P_c, we have avg_c P_c ≥ P_r. Therefore 2P_r ≤ ½ + ε + E₁ + O(1/Δ). The bound on e_{R,Rt} follows from the injection and |R₁| ≤ ζ_uΔ. The bound on (C-R) follows from b_R ≥ e_{R,Rt}/Δ^t. ∎

**Remark (asymptotics of E₁).** On the collar, ζ_u = Θ(2^{−2t/3}) and ε'_u = ε + 5ζ_u, so E₁ − 𝔇_u = O(K_ω2^{−2t/3} + tε) → 0. 𝔇_u is o(1) when the deficit on R_t(u) is not concentrated on the walk-heavy vertices: the walk-uniform average is ≤ (K₃+K₅t)ε/ζ_u = O(tρ). This is a hypothesis; it is not proved for adversarial placement.

**Theorem 15.4 (the general case is weak, PROVED).** Without the hypothesis R₁(u) ⊆ S, apply Lemma 15.2 to the H_R-edges zz' themselves. Combine it with the Alon–Hoory–Linial NB-walk lower bound (#NB walks of length ℓ ≥ n·d̄(d̄−1)^{ℓ−1}) in the bipartite graph B_u = H[R_{t−1}∩S, R_t∩S]. This gives only
  d̄(B_u) ≤ 1 + (¼ + O(E₁))^{1/(t−1)}Δ = (1 − (ln 4)/(t−1) + o(1/t))Δ,
i.e. e_{R,Rt} ≤ (1 − Θ(1/t))ζ_uΔ^t.
*Proof.*
- Σ_{zz'∈B_u}(T(z) + T(z')) = Σ_v d(v)T(v) ≥ #NB walks of length t in B_u ≥ 2e(d̄−1)^{t−1}, using Σ_v W_{ℓ+1}(v) ≤ Σ_v d(v)W_ℓ(v).
- Coverage for each edge gives T(z) + T(z') ≤ (½ + ε + E₁ + O(1/Δ))Δ^{t−1}. This is the same five-part split, with "stay" meaning NB walks that never leave I_u. ∎

**Why R₁(u) ⊄ S is cheap for the adversary (HEURISTIC, important).** If R₁(u) consists of non-S vertices, a deficit edge zp (z ∈ S, p ∉ S) at depth t−1 serves every u ∈ N_{t−2}(p) simultaneously. So "non-S corridors" can feed the R-regions of Θ(Δ^{t−2}) collar vertices per deficit edge, and Lemma DS cannot price the R-structure. Theorem 15.3's hypothesis is exactly what excludes corridors.

**Remark (coverage feeds the leak channel, PROVED).** In the setting of Thm 15.3, the down-walks from r that leave R at the last step land in A_t or A_{t−1}. These leaks are forced to be at least ¾ of the capacity, and they are exactly the H-edges counted by channel (C-leak). So coverage moves ζ-mass from (C-R) to (C-leak) instead of removing it. The combined ζ-linear budget stays Θ(ζ_uΔ^{t+1}): (C-leak) ≤ (½+η₁)Δ·e_H(R_{t−1},A_t) ≤ (½+η₁)ζ_uΔ^{t+1}. It is used only if the leak targets carry δ_u < 0, which the adversary can arrange (the ± halves of A_t^S in Prop 1.1(2)).

## 3. Scaling no-go: per-root constraints cannot kill the collar (PROVED relative to the listed constraints)
Let M-rep_κ be M-rep with the collar deficit multiplied by κ ≥ 1 (ζ_{V₁} = 2κφ_U²ε/ρ, |R_t(u)| = ζ_uΔ^{t−1}), using either channel at a fixed fraction of saturation. Its constraints change as follows:
- Lemma DS: Z/ε = 1 + 4κφ_U³ = 1 + 0.0135κ, far below K₃ = 44 for κ ≤ 3000.
- Cone-overlap CS: the ratio becomes 0.707/√κ < 1.
- Lemma P: unchanged, since it does not involve ζ.
- Rooted κ, ω, β, σ̂₂, Σwσ = 0, Lemmas 5.1–5.2, C3, C4: they enter only through ε'_u = ε + ζ_u/θ, which grows, so the constraints loosen.
- Theorems 15.3/15.4: (C-R) is now ≤ (1/16)ζ_u (resp. (1 − Θ(1/t))·¼ζ_u). The collar needs ≥ ½φ_U²p², so κ = 4 (resp. κ = 1 + O(1/t)) restores it.
- Every new constraint above is linear in ζ_u at fixed local shape, so it is absorbed by κ = O(1).

**Corollary 15.5 (method limit).** Any per-root inequality of the form Σ_{B(u)}δ_u² ≤ (Kε + cζ_u)Δ^{t+1}, with an absolute c > 0, leaves the collar alive. The c = 1/16 above came from genuine distance-t geometry. Killing the collar asymptotically needs one of two things:
- (a) **o(ζ) saturation:** e_{R,Rt}(u) + e_H(R_{t−1}, A_t)·1[δ_u<0] = o(ζ_u)Δ^t on collar roots, i.e. P_r → 0. Coverage gives only P_r ≤ ¼. A kill needs the leaked walks to be nearly injective and useful at rate 1 − o(1), which contradicts nothing local.
- (b) **a global decorrelation:** (1/(Δ|S|))Σ_Γ d_U(u)√ζ_u = o(√(ρε)). Equivalently, the deficit mass in N_H(U) is o(ε)|S| while U has density ρ. No per-root argument can see this, because it is a correlation between two different roots' data (u's deficit and x's piece membership).

## 4. Actual-graph realization (observation; wording corrected in round 16)
A graph realizing M-rep (or M-rep_κ) at ε → 0 has ω(L(G)^t) ≥ (3/2 − ε)Δ^t. For t ≥ 4 that would be a counterexample to the upper clause h_t(Δ) ≤ (1+o(1))Δ^t of the Cambie–Cames van Batenburg–de Joannis de Verclos–Kang conjecture. That clause is OPEN for t ≥ 4, so this does NOT rule the realization out. It only shows that building one is equivalent to (and would be) a counterexample, which makes it unlikely but not excluded. At t = 3 the clause is already FALSE (Kumar–Mohar–Pragada, arXiv 2607.02698: liminf h₃(Δ)/Δ³ ≥ 253/225), so there the collar argument carries no conjectural weight. [Round-17 correction: 'for t ≥ 4' added; see LIT_17.] At ε bounded away from 0 (all known constructions have ratio far below 3/2: at most about 253/225 at t = 3 and about 1 for t ≥ 4), the collar parameters ρ = 2^{2t/3}ε exceed 1 and the model is vacuous.

The method's limit is therefore shown *relative to per-root constraints* (§3), which is the strongest form available.

## 5. Net
- **New genuine constraints:** Lemma 15.1 (closure of R_t), Lemma 15.2 + Theorem 15.3 (coverage: e_{R,Rt} ≤ ¼ζΔ^t when R₁ ⊆ S), Theorem 15.4 (general, 1 − Θ(1/t)).
- **Outcome:** the collar survives, rescaled by κ = 4. Decisive negative for per-root methods (Corollary 15.5).
- **What would decide it:** a two-root decorrelation (b), or a kill of the non-S corridor (Theorem 15.3's hypothesis).

---
## 6. Post-review addendum (19:29 PT): agy R2 (notes/neon24/R2.md) and my verification

### 6.1 R2 verdicts I accept after re-derivation
- **Lemmas 15.1, 15.1′, 15.2: correct.** Lemma 15.1(a) needs Lemma A's side condition (1−θ)(1−ζ_u) ≥ 0.737, stated explicitly.
- **Thm 15.3 needs three fixes.**
  - P_c must be restricted to y_t ∈ R_t ∩ S.
  - The 𝔇_u normalisation is off by a factor of Δ.
  - With 1/(Δ−1)Σ_c, the coefficient of 𝔇 is 1. 𝔇 is removable by using a BFS-tree walk family (w^tree ≤ Δ).
- **Thm 15.4's e_{R,Rt} form is a GAP.** The channel form, via the 2-core, holds.
- **The leak-channel remark is WRONG.**
  - Coverage does not route the leaks into e_H(R_{t−1}, A_t).
  - The ± halves give only O(ζ^{3/2}).
  - The real (C-leak) mechanism concentrates r_u(x) ≈ Δ on ζ_uΔ^{t−1} vertices Y⁻ ⊆ A_t^S ∖ B with w_u = 1. This is worth ≤ ¼ζ_uΔ^{t+1}.
- **"κ = 4" is WRONG.**
  - Sharp cone-overlap CS keeps a factor φ_U (Σ_B w^act ≤ ½φ_UΔ^t). So M-rep at κ = 1 already violates it by 10/3, and the model needs κ ≥ 2/φ_U ≈ 13.3 (stacked cones) or κ ≥ 4/φ_U² ≈ 178 (uniform cones).
  - Both still pass Lemma DS (Z/ε ≤ K₃/3 ≈ 14.7, so κ ≤ 1012). **The collar survives, but as M-rep_κ with κ ≥ 13.3, not M-rep itself.**
- **Corollary 15.5 needs c ≳ 4·10⁻⁴.** For c < (1−2^{−1/6})²/(2(K₃/3 − 1)) ≈ 4.4·10⁻⁴, Lemma P + DS already kill the collar.
- **The non-S corridor is REAL.** Portal saturation σ = 0.81 costs |E_port| ≈ 1.09εΔ|S|, far below the DS cap of 14.7εΔ|S|. (1 − δ) saturation needs |E_port| ≳ δ⁻²|E₁|, so DS forces δ = Ω(t^{−1/2}).
- **§4 is correct.**

### 6.2 Theorem 15.6 (agy R2 §7.1; I re-derived it): Lemma-B crowding kills (C-R) at good roots (PROVED)
Let r ∈ R₁(u) ∩ S satisfy Lemma B's side condition. Then |N_{t−1}(r) ∩ S| ≥ |A_{t−1}(r) ∩ S| ≥ (1 − d₂(r))Δ^{t−1}.
Let Z ⊇ I_u ∪ Heavy_u be any set, and let W_r(Z) be the number of NB (t−1)-walks from r (first step ≠ u) ending in Z.
- Sphere vertices outside Z are endpoints of the remaining ≤ (Δ−1)^{t−1} − W_r(Z) walks (walks via u end in N_{t−2}(u) ⊆ I_u). So (1 − d₂(r))Δ^{t−1} ≤ |Z ∩ S| + (Δ−1)^{t−1} − W_r(Z).
- Hence **W_r(Z) ≤ (d₂(r) + |Z∩S|/Δ^{t−1})Δ^{t−1}.**
- With Z = I_u ∪ Heavy_u, the down-stay walks give e_{R,Rt}(u) ≤ ζ_uΔ^t·η_u, where η_u := max_{r∈R₁(u)} d₂(r) + 2ζ_u + 2K_ωε'_u/(1−ζ_u) + (K₃+K₅t)ε.
- So η_u = O(K_ω(ζ_r + ζ_u) + tε), and **(C-R) = o(ζ_u)** whenever R₁(u) ⊆ S_good.
- No rc ∈ E(H), Lemma 15.2 or 𝔇_u is needed. This supersedes Thm 15.3.

### 6.3 Theorem 15.7 (mine): the same crowding kills (C-leak) (PROVED; sent to agy as R3)
Assume R₁(u) ⊆ S_good, as in 15.6. For λ ∈ (0,1], put Y_λ := {x ∈ A_t^S : r_u(x) ≥ λΔ}. Then
- |Y_λ| ≤ e_H(R_{t−1}, A_t)/(λΔ) ≤ (ζ_u/λ)Δ^{t−1};
- for every (u-geodesic u→z with z ∈ R_{t−1}, H-edge zx with x ∈ Y_λ), its suffix r→…→z→x is a distinct NB (t−1)-walk from r ending in Y_λ. By Lemma 15.1′, every z has ≥ 1 R-geodesic.

So Σ_{x∈Y_λ} r_u(x) ≤ Σ_r W_r(Z ∪ Y_λ) ≤ ζ_uΔ·(η_u + ζ_u/λ)Δ^{t−1}. Then
  Σ_{A_t^S} r_u² ≤ λΔ·Σ_{x∉Y_λ} r_u + Δ·Σ_{Y_λ} r_u ≤ ζ_uΔ^{t+1}(λ + η_u + ζ_u/λ) = ζ_uΔ^{t+1}(η_u + 2√ζ_u) at λ = √ζ_u.

Combine with Prop 1.1(1) and r δ ≥ −½δ² − ½r²:
  **Σ_{A_t^S} δ_u² ≤ 2(1−ζ_u)(ε + ¼(λ_C − b_R) + O(1/Δ))Δ^{t+1} + 2Σ_{A_t^S}(w_u − m_u)w_u + (3η_u + 2√ζ_u)ζ_uΔ^{t+1}.**
So both ζ-channels of §0 become o(ζ_u) on roots u whose R₁ consists of good S-vertices.

### 6.4 What is left for the collar (precise)
- **(G1) Corridors.** R₁(u) ⊄ S_good: non-S corridors, or high-deficit S-corridors (ζ_r ≥ 0.1, which fit inside DS). R2 shows they are consistent with DS, F1 and F2 at saturation σ up to 1 − Θ(t^{−1/2}).
- **(G2) The (w − m) channel.** Σ_{A_t^S}(w_u − m_u)w_u is bounded via L1(e) by K_Bε'_uΔ^{t+1}, which contains ζ_u/θ. It is open whether its ζ_u-part is genuine (deficit or non-S parents at level t−1, or collisions) or an artefact of normalising j against Δ.

**Conditional Theorem 15.8 (PROVED, given 15.7).** Suppose that on every collar root u ∈ V₁:
- R₁(u) ⊆ {v ∈ S : ζ_v ≤ ζ*};
- the (w − m) channel is ≤ O(tε)Δ^{t+1}.
Then Σ_{B(u)}δ_u² ≤ O(tε)Δ^{t+1} + η*ζ_uΔ^{t+1}, with η* = O(K_ω(ζ* + ζ_u) + tε + √ζ_u).

Feeding this into the cone-overlap requirement Σ_Bδ_u² ≥ c·φ_U p²Δ^{t+1} (p² = ε/ρ ≫ tε) forces ζ_u ≥ cφ_U p²/η*. The collar's deficit mass is then ρ₁ζ_u ≥ Ω(ε/η*), which violates Lemma DS once η* < c'/K₃. **So M-rep-type collars are excluded asymptotically under (G1) and (G2).**

In Thm 1.2's bound the √ζ term acquires a factor √η*, i.e. the decorrelation target (b) holds with rate √η*. Whether this rate suffices for the full Theorem C″ chain (COND_2T3_PACKET A.7) is NOT yet checked.

**Net for target (1).** This is a genuine graph-theoretic narrowing. A collar can now live only when it is fed through corridors (G1), or through the unresolved (w − m) channel (G2). The method's limit (§3) stands only for corridor-fed collars.

---
## 7. Second addendum (20:01 PT): agy R3 (notes/neon24/R3.md) and my checks
- **Thms 15.6 and 15.7 are CORRECT-WITH-FIX** (R3 §a).
  - Lemma A's side condition is needed at u.
  - Add O(1/Δ) for N_{≤t−2}(u) to η_u.
  - The walk injection (y₁(z), …, z, x) is recoverable from its last two vertices.
- **Thm 15.8 is correct.**
- **G2 is KILLED (agy, PROVED; I re-derived the key steps).** This is a G2-free form of Prop 1.1:
  Σ_{B(u)} δ_u² ≤ Σ_{A_t^S} r_u² + j·e_{R,Rt} + 2(1−ζ_u)(ε + ¼(1−ζ_u)(λ_C − b_R) + ¾(K₃+K₅t)ε + O(1/Δ))Δ^{t+1}.
  The steps I re-checked:
  - the coefficient identity −¾ + ¾a + ¼r + (ζ/4)(1+a+r) = −((3+ζ)/4)δ_a − ((1+ζ)/4)δ_r, with a = 1−ζ−δ_a and r = ζ−δ_r;
  - the decomposition w − m = Σ_{G-parents}(w(z)−1) + #non-H parents;
  - Σ_{A_{t−1}}(w−1) ≤ δ_aΔ^{t−1} (from W_{t−1} ≤ jΔ′^{t−2});
  - the non-H parents counted by Lemma DS;
  - the pointwise inequality ¾(X−Y) − [(X−Y)X − (X−½)²] = ¼(1−X) + Y(X−¾) ≥ 0;
  - the cancellation ¾(1−ζ)δ_a ≤ ((3+ζ)/4)(1−ζ)δ_a.

  The collision mass that feeds (w − m) also shrinks a, and that shrinkage pays for it. Agy also ran 12,693 exact rational checks, with 0 violations.
- **Consequence: Conditional Thm 15.8 now needs only G1.** On every collar root u, R₁(u) must be contained in S_good = {ζ ≤ ζ*}.
- **G1 corridors (agy):**
  - Depth k = 1 (Thms 15.6/15.7) and depth k = 2 for (C-R) are killed (PROVED).
  - For 3 ≤ k = o(t), (C-R) is killed via σ^{k−1} crowding. **SKETCH:** it assumes a minimum degree σΔ in B_u*.
  - **Full-depth corridors survive.**
    - Unconditionally, d̄(B_u*) ≤ (2^{−1/6} + o(1))Δ.
    - A universal DS pricing bound gives σ_corr ≤ 1 − 1/(4√R_DS), with R_DS = |E_port|/|E₁| ≤ (K₃+K₅t)/(0.0405κ) for non-S corridors.
    - So constant saturation (e.g. 0.81) remains consistent with DS, F1 and F2.
- **C″ chain (agy R3 §d, NOT re-derived by me).** Assume G1 with ζ* = 2^{−βt}, D_max = O(1), the piece floor and H_exp. Then the chain closes at ε ≪ poly(t)^{−1}·2^{−max(1−β/3, 14/15)t}, i.e. 2^{−14t/15} for β ≥ 1/5. Compared with NEON_E934_23 Thm 1.3, the global cap ζ_u ≤ C_ζε^{1−θ} on Γ is replaced by a cap on R₁(u) only.

**Bottom line for target (1).**
- *Constraints proved:* closure (Lemma 15.1), coverage (Lemma 15.2), Lemma-B crowding (Thms 15.6 and 15.7), and the G2-free Prop 1.1.
- *What they exclude:* every collar that is fed through good S-vertices at shallow depth.
- *What survives:* the collar survives only as a **full-depth corridor-fed collar**. Its R-trees run through non-S or high-deficit vertices down to depth ≈ t−1, with constant saturation.
- *Realization:* for t ≥ 4, a realization in an actual graph at ε → 0 would be a counterexample to the upper clause of the Cambie et al. conjecture, which is open for t ≥ 4 (§4). That makes it unlikely, but it is NOT ruled out. (At t = 3 that clause is false, per KMP 2026; round-17 correction.)
- *Next target:* forbidding full-depth corridors. That needs a constraint on non-S / high-deficit vertices beyond Lemma DS.
