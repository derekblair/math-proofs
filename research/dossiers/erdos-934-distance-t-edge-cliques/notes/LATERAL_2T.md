# LATERAL_2T.md: c_t = Ω(1/(t·2^t)) via the lateral graph (round 9) — INDEPENDENTLY AI-VERIFIED for 3 ≤ t ≤ 200 (VERDICT9); all-t asymptotic: SKETCH

> **Status update (round 10).** The independent verifier ACCEPTED this note (verify/VERDICT9.md, [VER934-9]). It re-derived every step by hand, ran its own audits (9,243,196 exact checks at t = 3–6, 0 violations, including a new family built to stress the lateral graph) and its own 330-digit budget, which uses strict caps only.
> - **Certified, robust** (K₃ = 132, DS(5)×3, strict caps): **c_t = 10^{−(0.31t+7)} for every 3 ≤ t ≤ 200** (worst normalised total −0.134, at t = 3), plus the per-t robust table of §7: c₃ = 10⁻⁸, c₄ = c₅ = c₆ = 10⁻⁹, c₈ = 10⁻¹⁰, c₁₀ = c₁₂ = 10⁻¹¹, c₂₀ = 10⁻¹⁴, c₅₀ = 10⁻²³, c₁₀₀ = 10⁻³⁸.
> - My earlier report that 10^{−(0.31t+7)} fails at t = 3, 4 under these conditions was an artefact of my coarse μ grid (μ ∈ {½, 1, 2}). The verifier's optimiser uses μ ≈ 0.065, and my own script certifies at its parameter points (t = 3: −0.136; t = 4: −0.169).
> - **Thin upgrades** (certified, but with little margin): c₁₀ = 10⁻¹⁰ (−0.107), c₂₀ = 10⁻¹³ (−0.077), c₃₀ = 10⁻¹⁶ (−0.040).
> - **c₃ = 10⁻⁷ fails** (ε₀ = 10^-7.058 even with K₃ = 20.01 and strict caps).
> - The Lemma 4.4(1) multiplicity repair is load-bearing: the unrepaired Σmσ ≤ Σwσ fails at 407 pivots in the verifier's audit. The 4.4(2) repair rests on an exact identity, and my audits did not exhibit a case where the dropped term matters.
> - **Beyond t = 200 the claim c_t = Ω(1/(t·2^t)) is a SKETCH.** The scaling argument of §6–7 is not certified there.
> - The "minimal caps" columns below are informational only: the verifier certified with strict caps only.

**Original status (round 9): CANDIDATE.**

**Claim (verified for 3 ≤ t ≤ 200, VERDICT9).** For every 3 ≤ t ≤ 200 and every graph G with Δ(G) ≤ Δ, ω(L(G)^t) ≤ (3/2 − c_t)Δ^t with **c_t = 10^{−(0.31t+7)}** (robust), and the per-t robust values of §7. At t = 3 this gives 10⁻⁸, improving the verified 10⁻¹⁰ (T3_SQF, VERDICT8). Asymptotically c_t ≈ 10^{−0.30t}, i.e. 2^{−t} up to polynomial factors, against the 4^{−t} rate of SQRT_FREE. For t > 200, Ω(1/(t·2^t)) is a sketch.

**Relation to the barrier.** BARRIER_4T says test arguments in the monomial-ℓ¹ error model cannot beat 4^{−t}. This route is not such a test: it does not use the positivity test K_h at all. It compares one rooted second-moment quantity, Σ C_B², computed two ways.

## 0. Inputs (verified, used verbatim)
Setting, notation, and inputs are those of TGEN_L2.md / SQRT_FREE.md (VERDICT6/7). H is a t-strong clique in G with |E(H)| ≥ (3/2 − ε)Δ^t, S = V(H), θ = 1/5, η₁ = 1/6. For a root v: j = deg_H v, ζ_v = 1 − j/Δ, q_v = 1 − ζ_v, ε'_v = ε + ζ_v/θ, levels A_k = A_k(v), weights w = w_v, Δ' = Δ − 1. For x ∈ A_t: S(x) = {u ∈ N_H(v): d(u,x) = t−1}, m(x) = |N_H(x) ∩ A_{t−1}|, q(x) = |N_H(x) ∩ A'_t|, s(x) = J − m − q. B = B(v) is the set of endpoints of balanced E'-edges (w, m ∈ [(½−η₁)j, (½+η₁)j]), δ = w − j/2 on B. Per root, whenever (1−θ)(1−ζ_v) ≥ 0.737:
- (S1′) jΔ'^{t−1} − W_t ≤ ε'Δ^t; (S3′) Σ_{E'} Q ≤ 2J²ε'Δ^t; (S4′) |E_H(A'_t)| ≥ (½ − ε − 2.5ε')Δ^t;
- #unbal ≤ K_U ε'Δ^t; Σ_B s ≤ K_sB ε'Δ^t;
- Lemma A: ω := W(A_t∖B)/Δ^t ≤ K_ω ε';
- Lemma B: Σ_B δ² ≤ K_L2 ε' j²Δ^{t−1}; |Σ_B δ| ≤ S_δ jΔ^{t−1} with S_δ = K_Sδ ε'; (2 − d₃)Δ^{t−1} ≤ |B| ≤ (2 + 2S_δ)Δ^{t−1}; Σ_B m ≥ (1 − d₂)Δ^t, with d₂ = ζ + 2(t−1)ε + (1+K_B)ε' + ω and d₃ = 4(t−1)ε + 2(ε'+ω)/q + 2S_δ;
- L1(e): Σ_B (w − m) ≤ K_B ε' jΔ^{t−1}.
The constants K_B, K_U, K_sB, K_ω, K_L2, K_Sδ are the formulas of scripts/sqf/sqf_budget.py, evaluated at a cap q ≤ q_v (they decrease in q).
Global (Lemma DS): 1/Δ ≤ 2ε; Σ_{C₀} ζΔ ≤ K₃εΔ^t with K₃ = 44 (Lemma K3 gives 20.01 at t = 3; the verifier's general-t derivation gives ≈ 20.02); |S∖C₀| ≤ K₅tεΔ^{t−1} with K₅ = 1000; hence #{v ∈ S: ζ_v > z} ≤ (K₃/z + K₅t)εΔ^{t−1}; (3 − 2ε)Δ^{t−1} ≤ |S| ≤ (3 + λ_C)Δ^{t−1}.
- F1 (paper Lemma 2.2): there are no G-edges from A_k to R_{k+1}.
- F2: for xy ∈ E(H) with x, y ∈ A_t, S(x) ∪ S(y) = N_H(v) (the t-strong clique condition for the edges vu and xy), and w(x) ≥ |S(x)|.

**Side conditions.** The inputs above need only (1−θ)(1−ζ) ≥ 0.737 and η₁ ≤ min(2θ, 1/6) at the cap where they are used. The extra per-root caps of the SQRT_FREE budget (S_δ,cap ≤ 0.05, bal_pos, ω_cap ≤ 1) belong to its G-budget. They are not used here. The budget is run both ways: "minimal" and "strict" (the strict caps imposed at the pivot cap ζ_Γ as well). **This is the point I most want attacked** (Neon brief, item 1).

## 1. Objects
Fix v₀ ∈ S, B = B(v₀), U = N_H(v₀), j = |U|. For x ∈ B put f_x ∈ {±1}^U, f_x(u) = 2·1[u ∈ S(x)] − 1, F the |B|×j matrix with rows f_x, and C = C_B(v₀) = FᵀF/|B| (so C_uu = 1). The lateral graph is L = H[B]. Every H-edge with both ends in B is balanced, since balance is a condition on the endpoints. So E(L) is the set of balanced edges. For u, u' ∈ V(G), N_{t−1}(u) is the set of vertices at distance exactly t−1, and a(u,u') = |N_{t−1}(u) ∩ N_{t−1}(u')|/Δ^{t−1} ∈ [0,1].

The argument computes Φ := Σ_{v₀ ∈ G_ok} Σ_{u≠u' ∈ U} C_{uu'}² two ways:
- **below**, from Blakley–Roy on L (≈ 2^{−t}Δ² per root);
- **above**, from C ≈ 2a − 1 and E(a − ½)² = O(ε) over distance-2 pairs.

## 2. Two exact lemmas
**Lemma 2.1 (deficit).** Put def(x) = w(x) − |S(x)| ≥ 0 on B. Then
  Σ_B def ≤ K_S ε'Δ^t, with K_S = [1/(θq²) + (½+η₁)(K_sB + K_U)]/(½ − η₁).
*Proof.* For a balanced edge xy, F2 gives |S(x)| + |S(y)| = j + |S(x) ∩ S(y)| ≥ j. So def(x) + def(y) ≤ w(x) + w(y) − j. Let bal(x) be the number of balanced edges at x and unb(x) the number of other E'-edges at x. Then bal = q − unb and q = J − m − s ≥ (½ − η₁)j − s, because J ≥ j and m ≤ (½+η₁)j. Summing def(x) + def(y) over balanced edges and using def ≤ w ≤ (½+η₁)j:
  (½−η₁)j Σ_B def ≤ Σ_bal (w(x) + w(y) − j) + (½+η₁)j (Σ_B s + Σ_B unb).
An unbalanced E'-edge has at most one endpoint in B, so Σ_B unb ≤ #unbal ≤ K_Uε'Δ^t. On a balanced edge, 2J − w(x) − w(y) ≥ (1 − 2η₁)j ≥ 2θj, and every other term of Q is nonnegative (w ≥ m), so Q(x,y) ≥ (2J − w(x) − w(y))(w(x) + w(y) − j) ≥ 2θj(w(x) + w(y) − j). By S3′, Σ_bal (w(x)+w(y)−j) ≤ J²ε'Δ^t/(θj) ≤ ε'Δ^{t+1}/(θq). Divide by (½−η₁)j = (½−η₁)qΔ. ∎ [audit L2.1_*]

**Lemma 2.2 (refined F3 telescope).** For y ∈ A_k (k ≥ 1), let p(y) be the number of G-neighbours at level k−1 and lat(y) the number at level k. Put X_k = Σ_{A_k} w(p − 1 + lat). Then Σ_{k=1}^{t−1} Δ'^{t−1−k} X_k ≤ jΔ'^{t−1} − W_t ≤ ε'Δ^t.
*Proof.* For z ∈ A_{k+1}, w(z) = Σ_{y ∈ A_k ∩ N(z)} w(y), and y has at most Δ − p(y) − lat(y) neighbours at level k+1. So W_{k+1} ≤ Σ_{A_k} w(Δ' − (p − 1 + lat)) = Δ'W_k − X_k. With W₁ = j, iterate and use S1′. ∎ [audit F3_refined]
In particular X₁ = Σ_{y ∈ N_H(v)} lat(y) ≤ ε'Δ²(Δ/Δ')^{t−2}.

## 3. Lower side (Lemmas 4.1–4.3; Neon's route, my constants)
Fix v₀ with ζ_{v₀} ≤ ζ_ok, and a trimming parameter η = c_η/t with η' := η − ζ_ok/2 > 0 and α ∈ (0,1).

**Lemma 4.1 (edge flips).** For xy ∈ E(L), ‖f_x + f_y‖² = 4|S(x) ∩ S(y)| ≤ 4(w(x) + w(y) − j). Hence E_flip := Σ_{E(L)} ‖f_x + f_y‖² ≤ 4ε'Δ^{t+1}/(θq).
*Proof.* (f_x(u) + f_y(u))² is 4 if u ∈ S(x) ∩ S(y) and 0 otherwise, because S(x) ∪ S(y) = U. Then use the proof of Lemma 2.1. ∎ [L4.1_*]

**Lemma 4.2 (trimming, Blakley–Roy).** Let Z₀ = {x ∈ B: m(x) < (½ − η)Δ}, V₁ = B∖Z₀, L₁ = L[V₁], D := (½ + η)Δ.
1. deg_L(x) ≤ q(x) ≤ Δ − m(x), so Δ(L₁) ≤ D.
2. |Z₀| ≤ K_z ε'Δ^{t−1}, with K_z = K_L2/(αη')² + K_B/((1−α)η').
   *Proof:* j/2 ≥ (1 − ζ_ok)Δ/2, so x ∈ Z₀ gives −δ(x) + (w − m)(x) > η'Δ. Hence either −δ > αη'Δ or w − m > (1−α)η'Δ. Apply Markov to Lemma B (Σδ² ≤ K_L2 ε'Δ^{t+1}) and to L1(e) (Σ(w − m) ≤ K_B ε'Δ^t).
3. 2|E(L₁)| ≥ eΔ^t, with 1 − e ≤ 2ε + (5 + 2K_U + 2K_z)ε'. (By S4′ and #unbal, |E(L)| ≥ (½ − ε − (2.5 + K_U)ε')Δ^t, and deleting Z₀ removes at most Δ|Z₀| edges.)
4. (Blakley–Roy) 1ᵀA_{L₁}^{t−1}1 ≥ (2E₁)^{t−1}/|V₁|^{t−2}. Backtracking walks of length t−1 number at most (t−2)|V₁|D^{t−2}: choose the first backtrack position r ∈ [1, t−2]; then x_{r+1} = x_{r−1} is forced. So the number of non-backtracking (NB) walks satisfies W₁ ≥ (2E₁)^{t−1}/|V₁|^{t−2} − (t−2)|V₁|D^{t−2}. ∎ [L4.2_*]

**Lemma 4.3 (truncation, sign, Cauchy–Schwarz).** Let N_{xy} be the number of NB (t−1)-walks x→y in L₁, T̃_{xy} = 1[N_{xy} > 0] (zero on Z₀), and Σ_T = Σ T̃. Let κ(x) = 1 − |N_{t−1}(x)|/Δ^{t−1}.
1. W₁ − Σ_T ≤ Δ^{t−1} Σ_{x ∈ V₁} κ(x).
   *Proof:* (N − 1)⁺ is monotone in N, and N^{L₁} ≤ N^G. In G there are at most Δ(Δ−1)^{t−2} ≤ Δ^{t−1} NB (t−1)-walks from x, and every y ∈ N_{t−1}(x) has at least one (a geodesic).
2. With σ_t = (−1)^{t−1}, σ_t Σ_{x,y} T̃_{xy}⟨f_x, f_y⟩ ≥ jΣ_T − Λ, where Λ = (t−1)²(D−1)^{t−2}E_flip.
   *Proof:* Choose one NB walk x₀…x_{t−1} for each pair with T̃ = 1. Telescoping gives f_{x₀} − σ_t f_{x_{t−1}} = Σ_r (−1)^r(f_{x_r} + f_{x_{r+1}}). Then Cauchy–Schwarz and ‖f_x − σf_y‖² = 2j − 2σ⟨f_x, f_y⟩ apply. A given edge, at a given position, in a given orientation, lies in at most (D−1)^{t−2} NB walks, so Σ over the chosen walks of Σ_r ‖f_{x_r} + f_{x_{r+1}}‖² ≤ 2(t−1)(D−1)^{t−2}E_flip(L₁) ≤ 2(t−1)(D−1)^{t−2}E_flip.
3. ‖C‖_F²/j² ≥ Σ_T/|B|² − 2Λ/(j|B|²), unconditionally.
   *Proof:* |tr(T̃FFᵀ)| ≤ ‖T̃‖_F‖FFᵀ‖_F = √Σ_T · |B|‖C‖_F. Put X = |B|‖C‖_F/j. Then X√Σ_T ≥ Σ_T − Λ/j. If the right side is positive, X² ≥ (Σ_T − Λ/j)²/Σ_T ≥ Σ_T − 2Λ/j; otherwise Σ_T − 2Λ/j ≤ 0 ≤ X². ∎ (If V₁ = ∅ then e ≤ 0, and the per-root bound below is negative, hence trivial.) [L4.3_*]

**Per-root lower bound (linearised).** Use |V₁| ≤ |B| = bΔ^{t−1}, b ∈ [b_min, 2 + 2S_δ], and e^{t−1}(1 + S_δ)^{−t} ≥ 1 − (t−1)(1−e) − tS_δ, which is trivial when the right side is negative. Also κ(x) ≤ d₂(x) for x ∈ Γ := {ζ ≤ ζ_Γ}, because |N_{t−1}(x)| ≥ |A_{t−1}(x)| ≥ Σ_{B(x)} m/Δ. Hence Σ_{x∈V₁} κ ≤ Σ_{x∈S} κ ≤ (D̂₂ + φ_Γ)|S|, which is the same for every v₀. Removing the diagonal costs j/j² = 1/(qΔ). Altogether:
  (1/j²) Σ_{u≠u'} C_{uu'}² ≥ 2^{−t}[1 − (t−1)(2ε + (5 + 2K_U + 2K_z)ε') − tK_Sδ ε'] − 2ε(t−2)(½+η)^{t−2}/b_min − s_max(D̂₂ + φ_Γ)/b_min² − 2ε/q − 8(t−1)²(½+η)^{t−2}ε'/(θq²b_min²).
Here D̂₂ = Σ_Γ d₂/|S| ≤ Z_Γ + 2(t−1)ε + (1 + K_B + K_ω)E_Γ, φ_Γ = |S∖Γ|/|S|, Z_Γ = Σ_Γ ζ/|S|, E_Γ = ε + Z_Γ/θ, and b_min = 2 − d₃ at the cap ζ_ok.
Multiply by j² ≥ q_ok²Δ² (main term) and by j² ≤ Δ² (error terms), then sum over G_ok = {ζ ≤ ζ_ok}. Every error term is affine in ε'_{v₀}. So
  Φ ≥ Δ²|S|·LB, with LB = q_ok²(1 − φ_ok)2^{−t} − Λ̄,
where Λ̄ is the display above with ε' replaced by E_ok = ε + Z_ok/θ and Z_ok = (K₃ + K₅tζ_ok)ε/(3 − 2ε) (DS(3), DS(5)). Neon's t³ cut-off on G_ok is no longer needed: Lemma 4.2(2) only requires ζ_ok < 2c_η/t = O(1/t), and one value, ζ_ok = 3·10⁻⁶, works for every 3 ≤ t ≤ 200 (E934-16 wording fix).

## 4. Upper side I: the distance-2 variance (Lemma 4.4(1), repaired)
Let 𝒯 be the set of triples (v₀, u, u') with v₀ ∈ S and u ≠ u' ∈ N_H(v₀). Then |𝒯| = Σ j(j−1) ≤ Δ²|S|. Fix ζ_Γ and split 𝒯:
- (i) u ∉ Γ: at most Δ²|S∖Γ| triples.
- (ii) u ∈ Γ and uu' ∈ E(G): for fixed u there are at most tri(u) ≤ X₁(u) ≤ ε'_uΔ²(Δ/Δ')^{t−2} such triples, since lat(v₀) counts the u' ∈ N_G(u) ∩ N(v₀).
- (iii) u ∈ Γ and d(u,u') = 2.
On (i) and (ii), (a − ½)² ≤ ¼.

**Pointwise bound on (iii).** Take u as the root; then u' ∈ A₂(u), since v₀ ∈ N_H(u) is a parent. Every x ∈ N_{t−1}(u) ∩ N_{t−1}(u') is the end of a geodesic u' = y₀, …, y_{t−1} = x. Its levels (relative to u) go from 2 to t−1 in t−1 steps, so 2·#down + #lat = 2. Either
- the path is *good*: up to A_t, then one step down (F1 keeps the rising part in A); or
- it has a first non-rising step at y ∈ A_k, 2 ≤ k ≤ t−1. That step is down (excluding the predecessor: p(y) − 1 choices for k ≥ 3, p(u') for k = 2) or lateral (lat(y)). The rest of the path is geodesic, so it has at most Δ'^{t−k} continuations.

Let P_{u'}(y) be the number of rising paths u' → y. Then
  aΔ^{t−1} ≤ Σ_{A_t} P(y)p(y) + (p(u') + lat(u'))Δ'^{t−2} + Σ_{k=3}^{t−1} Σ_{A_k} P(y)(p − 1 + lat)Δ'^{t−k}.  [L4.4a_class]
On A_t, p ≤ w + r, where r(y) is the number of neighbours in R_{t−1}; on B, w = j/2 + δ; off B, p ≤ Δ. Also Σ_{A_t} P ≤ Δ'^{t−2}. Hence
  a − ½ ≤ σ + β,  σ := Σ_B Pδ/Δ^{t−1} (|σ| ≤ η₁),  β := [Σ_B Pr + ΔΣ_{A_t∖B} P + Bad]/Δ^{t−1} ≥ 0.  [L4.4a_good, _pt, _sig_inf]

**Weighted sums at u.** Weight u' by w(u') = w_u(u'). Induction on the level gives Σ_{u'∈A₂} w(u')P_{u'}(y) = w(y) [L4.4a_wid]. Hence:
- Σ wβ ≤ Δ²[(½+η₁)ζ_u + (K_ω + 1)ε'_u + 1/Δ]. Use Σ_B wr ≤ (½+η₁)jΔ|R_{t−1}| with |R_{t−1}| ≤ (Δ−j)Δ'^{t−2} (F1: R_{t−1} descends from R₁), ΔW(A_t∖B) = ωΔ^{t+1}, and Σ w·Bad = W₂Δ'^{t−2} + Δ'Σ_{k≥2} Δ'^{t−1−k}X_k ≤ jΔ'^{t−1} + Δ'ε'Δ^t (Lemma 2.2). [L4.4a_beta]
- Σ wσ = Σ_B wδ/Δ^{t−1} = [(j/2)Σδ + Σδ²]/Δ^{t−1}, so |Σ wσ| ≤ (½K_Sδ + K_L2)ε'_uΔ². [L4.4a_sig_id]
- Σ wσ² ≤ (½+η₁)K_L2 ε'_uΔ², by Cauchy–Schwarz (Σ_B Pδ)² ≤ Δ'^{t−2}Σ_B Pδ². [L4.4a_sig2]

**Multiplicity (the GAP Neon E934-15 found).** In 𝒯 the pair (u,u') of type (iii) occurs m(u,u') = |N_H(u) ∩ N_H(u')| times, and m ≤ w_u(u') [L4.4a_m<=w]. The nonnegative quantities β and σ² may be bounded with weight w. The signed σ may not, so:
  Σ mσ ≤ Σ wσ + η₁Σ (w − m), and Σ_{u∈Γ} Σ_{u'} (w − m) ≤ Σ_{v₀∈S} deg_H(v₀)·ζ_{v₀}Δ ≤ Δ²Σ_S ζ.  [L4.4a_wm]
(Here w − m counts the G∖H-edges v₀u' with v₀ ∈ N_H(u).)

**L¹ trick.** Put f = a − ½ − σ. Then f ≤ β, |f| ≤ ½ + η₁, f² ≤ (½+η₁)|f|, and |f| = 2f⁺ − f. Also (a − ½)² ≤ (1+μ)f² + (1 + 1/μ)σ². Summing with weight m over (iii):
  Σ_(iii) m(a−½)² ≤ (1+μ)(½+η₁)[2Σ wβ − Σ_(iii) m(a−½) + Σ mσ] + (1 + 1/μ)Σ wσ².

**Lower count (restricted to good x).** Σ_𝒯 aΔ^{t−1} = Σ_x Σ_{v₀} n(n−1), with n = |N_H(v₀) ∩ N_{t−1}(x)| ≥ m_x(v₀) for v₀ ∈ B(x). For x ∈ Γ, Cauchy–Schwarz on B(x), Σ_{B(x)} m ≤ Δ^t, and Lemma B give Σ_{B(x)} m(m−1) ≥ Δ^{t+1}[½(1 − 2d₂ − S_δ) − 1/Δ] [L4.4a_CS_x, _lower]. With |𝒯| ≤ Δ²|S|:
  Σ_𝒯 (a − ½) ≥ −Δ²[½|S∖Γ| + Σ_Γ (d₂ + S_δ/2 + 1/Δ)].
Since a − ½ ≤ ½ on the excluded triples, −Σ_(iii) m(a − ½) ≤ −Σ_𝒯 (a − ½) + ½Δ²|S|(φ_Γ + X̂₁), with X̂₁ = (Δ/Δ')^{t−2}E_Γ.

**Result.** (1/(Δ²|S|)) Σ_𝒯 (a − ½)² ≤ V, where
  V = (1+μ)(½+η₁)F + (1 + 1/μ)σ̂₂ + ¼(φ_Γ + X̂₁),
  F = 2β̂ + Â + σ̂,
  β̂ = (½+η₁)Z_Γ + (K_ω+1)E_Γ + 2ε,
  Â = ½φ_Γ + D̂₂ + ½K_Sδ E_Γ + 2ε + ½(φ_Γ + X̂₁),
  σ̂ = (½K_Sδ + K_L2)E_Γ + η₁Z_S,
  σ̂₂ = (½+η₁)K_L2 E_Γ,
with Z_S = (K₃ + K₅t)ε/(3 − 2ε) and constants at the cap ζ_Γ. This is O(tε) and has no 2^{t} or t³ factor.

## 5. Upper side II: C_B against 2a − 1 (Lemma 4.4(2), repaired)
Fix v₀ ∈ G_ok. Let M_u = |N_{t−1}(u) ∩ B|, D_u = Δ^{t−1} − M_u ≥ 0, d_u = D_u/Δ^{t−1}, e = |N_{t−1}(u) ∩ N_{t−1}(u') ∖ B|/Δ^{t−1} ∈ [0, min(d_u, d_{u'})], and b = |B|/Δ^{t−1}. Since f_x(u)f_x(u') = 4χχ' − 2χ − 2χ' + 1, there is an **exact identity** [L4.4b_id]
  C_{uu'} − (2a − 1) = (2a − 2)(2/b − 1) + (2d_u + 2d_{u'} − 4e)/b.
Hence |C − (2a − 1)| ≤ 2|2 − b|/b + 2(d_u + d_{u'})/b. Since |C − (2a − 1)| ≤ 2, averaging gives
  (1/j²) Σ_{u≠u'} (C − (2a − 1))² ≤ 4|2 − b|/b + 8d̄/b,  d̄ = Σ_u D_u/(jΔ^{t−1}).  [L4.4b_avg]
**The deficit.** Σ_u M_u = Σ_B |S(x)|, so Σ_u D_u = jΔ^{t−1} − W(B) + Σ_B def. This is exact [L4.4b_Dsum]. Neon's 4.4(2) dropped the def term and the out-of-B mass. Then
  jΔ^{t−1} − W(B) ≤ j(t−1)Δ^{t−2} + ε'Δ^t + ωΔ^t,
and Lemma 2.1 bounds Σ_B def. So d̄ ≤ (t−1)/Δ + (1 + K_ω + K_S)ε'/q. Also |2 − b| ≤ d₃ + 2S_δ and b ≥ b_min. Summing j² ≤ Δ² over G_ok:
  (1/(Δ²|S|)) Σ_{G_ok} Σ_{u≠u'} (C − (2a − 1))² ≤ Comp := [4(D̂₃ + 2K_Sδ E_ok) + 8D̄]/b_min,
with D̂₃ = 4(t−1)ε + 2(1 + K_ω)E_ok/q_ok + 2K_Sδ E_ok and D̄ = 2(t−1)ε + (1 + K_ω + K_S)E_ok/q_ok.

## 6. Assembly
C² ≤ (1+λ)(2a−1)² + (1 + 1/λ)(C − (2a−1))², and (2a−1)² = 4(a−½)². Extend the sum of (a−½)² from G_ok to S. Then
  LB·Δ²|S| ≤ Φ ≤ Δ²|S|·[4(1+λ)V + (1+1/λ)Comp] =: Δ²|S|·UB.
**Contradiction whenever UB − LB < 0** with all side conditions: ζ_ok ≤ ζ_Γ, ζ₀ (max root, DS(1)) < ζ_ok, (1−θ)(1−ζ_Γ) ≥ 0.737, ζ_Γ ≤ 1/20, η₁ ≤ min(2θ, 1/6), η' > 0, η ≤ ½, ε ≤ 1/216000, b_min ≥ 1, s_max ≤ 3.1, φ_ok < ½, LB > 0. In that case no such H exists, so ω(L(G)^t) < (3/2 − ε)Δ^t.
**Why 2^{−t}, and no better.** LB has main term 2^{−t}: L₁ has degree ≈ Δ/2 on ≈ 2Δ^{t−1} vertices. UB is O(tε). Hence ε₀ ≈ 2^{−t}/poly(t). Neon E934-14 §4.3 gives a configuration (2^{t−1} disjoint bipartite components carrying independent sign patterns) in which E C_B² really is ≈ 2^{−(t−1)}. Then |a − ½| ≈ 2^{−t/2} costs only ε ≈ 2^{−t}. So this one-root argument cannot do better than 2^{−t}.

## 7. Certified budget (scripts/lat2t/lat2t_budget.py)
mpmath, 300 digits. A deterministic grid over (ζ_Γ, ζ_ok, c_η, λ, α, μ) is searched at 30 digits. The total at the chosen point is then re-evaluated at 300 digits, with every side condition checked. ε₀ is found by bisection in log₁₀ε. The quoted c_t is the next full power of ten below ε₀, and the "norm" column is 2^t × total there.
| t | ε₀ (minimal caps) | ε₀ (strict caps) | thin quote (K₃=44; next power of 10) | **robust c_t** (K₃=132, DS(5)×3, strict caps): value, norm | verified (SQRT_FREE; t=3: T3_SQF) | gain (orders) |
|---|---|---|---|---|---|---|
| 3 | 10^-7.315 | 10^-7.479 | 10^-8 | **10^-8**, -0.1009 | 10^-10 | 2 |
| 4 | 10^-7.611 | 10^-7.771 | 10^-8 | **10^-9**, -0.8237 | 10^-11 | 2 |
| 5 | 10^-7.908 | 10^-8.067 | 10^-8 | **10^-9**, -0.6515 | 10^-12 | 3 |
| 6 | 10^-8.209 | 10^-8.366 | 10^-9 | **10^-9**, -0.3074 | 10^-13 | 4 |
| 8 | 10^-8.812 | 10^-8.962 | 10^-9 | **10^-10**, -0.7266 | 10^-14 | 4 |
| 10 | 10^-9.419 | 10^-9.563 | 10^-10 | **10^-11**, -0.8910 | 10^-15 | 4 |
| 12 | 10^-10.029 | 10^-10.165 | 10^-11 | **10^-11**, -0.5636 | 10^-16 | 5 |
| 16 | 10^-11.250 | 10^-11.372 | 10^-12 | **10^-12**, -0.2983 | 10^-19 | 7 |
| 20 | 10^-12.470 | 10^-12.578 | 10^-13 | **10^-14**, -0.8871 | 10^-21 | 7 |
| 30 | 10^-15.496 | 10^-15.595 | 10^-16 | **10^-17**, -0.8827 | 10^-27 | 10 |
| 50 | 10^-21.547 | 10^-21.628 | 10^-22 | **10^-23**, -0.8734 | 10^-40 | 17 |
| 100 | 10^-36.664 | 10^-36.709 | 10^-37 | **10^-38**, -0.8475 | 10^-70 | 32 |
| 150 | 10^-51.768 | 10^-51.788 | 10^-52 | **10^-53**, -0.8170 | 10^-101 (uniform) | 48 |
| 200 | 10^-66.865 | 10^-66.865 | 10^-67 | **10^-68**, -0.7813 | 10^-132 (uniform) | 64 |

**Quote convention (round 9, after E934-16).** The *robust* c_t is the headline. It is the largest power of ten that certifies with K₃ tripled (132), the DS(5) constant tripled, and the strict caps (robust_quotes.py, logs/robust_quotes.log). The thin quotes at K₃ = 44 also certify (logs/recheck_*.log), but some sit only 0.04–0.4 orders below ε₀. At t = 4, 5, 8, 100 they fail with K₃ = 132 (Neon E934-16), and they are labelled thin. Columns for K₃ = 132 alone are in logs/table_K132*.log.
(Logs: scripts/lat2t/logs/table_*.log. Parameters at the optimum, for t ≤ 16 with minimal caps: ζ_Γ = 10⁻³, ζ_ok = 3·10⁻⁶ to 3·10⁻⁵, c_η = 1.2, λ = 0.7–1, α = 0.7, μ = 0.5.)

**VERDICT9 (round 10).** Headline: **robust c_t = 10^{−(0.31t+7)} for 3 ≤ t ≤ 200** (verifier, worst −0.134 at t = 3; small μ ≈ 0.065). Thin upgrades: c₁₀ = 10⁻¹⁰, c₂₀ = 10⁻¹³, c₃₀ = 10⁻¹⁶. c₃ = 10⁻⁷ fails. The paragraph below is the round-9 record, where the 0.31t+7.5 form was my conservative fallback.

**Uniform forms (certified at 300 digits for every t with 3 ≤ t ≤ 200).**
- **Robust: c_t = 10^{−(0.31t+7.5)}.** It holds with K₃ = 132, DS(5)×3 and strict caps all at once (logs/uni_031_75_K132_K5x3_strict.log, worst −0.666, at t = 3).
- Baseline: c_t = 10^{−(0.31t+7)}, at K₃ = 44. Worst −0.757 at t = 3 with minimal caps and −0.646 with strict caps (uni_031_7_{min,strict}.log). Under K₃ = 132 + DS(5)×3 + strict caps it **fails at t = 3 (+0.056) and t = 4 (+0.014)** and holds for t ≥ 5 (uni_031_7_K132_K5x3_strict.log). Neon's statement that it survives K₃ = 132 + DS(5)×3 refers to its spot checks with minimal caps.
Against the verified 10^{−(0.62t+8)}, the robust form gains 0.31t + 0.5 orders: 1.7 at t = 4, 31.5 at t = 100, 62.5 at t = 200.
**Robustness.** See the robust column and the quote convention above. With K₃ = 132 alone, the thin quotes fail at t = 4, 5, 8 and 100 (E934-16) and survive elsewhere.
**Asymptotics.** ε₀(t) ≈ 10^{−(0.302t + 6.4)}. The slope is log₁₀2 = 0.301 plus a slowly varying correction (the t² in K_z and Λ, and the t in UB). This matches Ω(1/(t·2^t)) up to the polynomial factor.


## 8. Exact audits (scripts/lat2t/lat2t_audit.py)
Exact rational arithmetic, at every root of true t-strong cliques (sampled roots on large graphs). Coverage: θ = 1/5; η₁ ∈ {1/20, 1/10, 1/6}; η ∈ {1/(5t), 2/(5t), 4/(5t), 1/4}; α ∈ {1/2, 7/10}. Families: t=3: O₄, PG(2,2), PG(2,3), C₇[1], C₇[2], Petersen; t=4: Tutte–Coxeter, W(3), O₄, C₉[1], C₉[2]; t=5: C₁₁[1], C₁₁[2]. Each family also appears with random H-edge deletions, with added G-edges plus a greedy clique, and in random greedy cliques. Checked items:
- F3_refined, L2.1_*;
- L4.1_* (identity, F2, edge, sum);
- L4.2_* (degree cap, Z₀ membership and count, E₁, Blakley–Roy, NB);
- L4.3_* (collisions per x and total, sign preservation, monotonicity of E_flip, linearised Cauchy–Schwarz);
- L4.4a_* (classification, p ≤ w + r, good, pointwise, |σ| ≤ η₁, the w-identity, ΣP, β, σ, σ², the r-sum, |R_{t−1}|, triangles ≤ X₁, m ≤ w, Σ(w − m), the lower count, CS at x, #triples);
- L4.4b_* (identity, pointwise, average, the D-sum and chain, e ≤ min d).
| t | seed | instances | exact checks | result |
|---|---|---|---|---|
| 3 | 1 (smoke) | 3 | 146,526 | NO VIOLATION |
| 3 | 41 | 406 | 2,625,146 | NO VIOLATION |
| 4 | 42 | 125 | 260,729 | NO VIOLATION |
| 5 | 43 | 42 | 62,557 | NO VIOLATION |
Total (seeds 41–43): **2,948,432 checks, 0 violations** (logs: scripts/lat2t/logs/audit_*.log, with per-label counts).

## 9. Caveats
1. Inherited from SQRT_FREE/TGEN_L2 (verified, but hand-proved): K₃ (44 used; 20.01 by Lemma K3), the DS(5) constant 1000t, and the constants of S1′–S4′, Lemma A and Lemma B at non-maximum roots. The robustness columns (K₃ = 132; DS(5)×3) are in §7.
2. The "minimal caps" claim (§0) is new and unverified. The strict column does not depend on it.
3. In the small audits B is often small, and Lemma 4.3 is then checked on small L₁. Blakley–Roy and the walk counts are exact theorems, and the audit only guards against transcription errors.
4. This is a candidate. It has not been independently verified. Neon (the author of the route, so not independent) reviewed the repairs in E934-16 (notes/NEON_E934_16.md): **ACCEPT-WITH-FIXES**, no FATAL error, no GAP or ERROR in the repaired proofs or the budget. Its independent 300-digit re-implementation agrees to 0.00e+00 at 16 points, and its rerun reproduces every printed digit. The fixes, all applied in round 9:
   - the O(1/t) wording for ζ_ok;
   - ζ_ok ≤ ζ_Γ and ζ₀ < ζ_ok listed as side conditions, and checked in the script;
   - the strict bal check now includes the L_m term, as in sqf_budget.py;
   - the unused grid key was dropped;
   - notation (Q ≥ (2J − w − w)(w + w − j); K3 = 20.01 is a t = 3 result);
   - placeholders filled;
   - robustness of the thin per-t quotes stated (§7).
5. **Quote margins.** The per-t quotes are the next power of ten below ε₀, and some sit only 0.04–0.4 orders below it. Unlike the SQRT_FREE tables, they are not a full order below. The robust statements are c₃ = 10⁻⁸ and the uniform form 10^{−(0.31t+7)}. Both survive K₃ = 132 together with DS(5)×3 (§7).

## AI_VERIFICATION_LOG
- **Round 37 (2026-12-07): independent AI verification, not peer review.** Bossman's second Neon lane at commit e6169177 (still valid at the current head; R-D board msg_2203b707-..._31): c₃ = 10⁻⁸ PASSES. The per-t bound PASSES for t = 3..200; beyond 200 there is only a sketch. 171,005 exact checks found 0 violations. The mpmath/numpy/networkx scripts could not run in that lane.
