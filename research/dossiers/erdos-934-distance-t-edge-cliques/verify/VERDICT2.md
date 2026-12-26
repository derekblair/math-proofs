# [VER934-2] Follow-up verification (PR #310 head 416cbb3): ζ = ε^0.832 ⇒ c = 10⁻³⁶ at t = 3, and the GEN_T "all t ≥ 3" formal Krein claims
Verifier: executor subagent, 2026-12-05 PST. New code only (v_budget_alpha.py, v_gent.py); author's files untouched. AI-verified, not peer reviewed. No Neon run for this follow-up.

## A. c = 10⁻³⁶ via ζ = ε^0.832: VERIFIED (DS step-3 constant now carries weight; see A3)
A1. Where ζ enters (I re-checked every use; nothing depends on the exponent 2/3):
- Theorem G / Cor S′(ζ): needs only 0 < ζ ≤ 1/20 and (1−√ζ)(1−ζ) ≥ 0.737 (ζ = 1.1e−30 at ε = 1e−36). Err ≤ √ζ|E_H(A′)|, so ε′ = ε + 1.5ε^{α/2} (1.6e−15), η = ε′^{1/3} (1.17e−5); ε′/η² = η for any α.
- Core C = {deg_H ≥ (1−ζ)Δ}; |R₁| ≤ ζΔ, |R₂| ≤ ζΔ², j ≥ (1−ζ)Δ: all linear in ζ, valid for any ζ.
- DS step 6: |Bad| ≤ (44ε/ζ + 2000ε)Δ² = β₀Δ², valid for every ζ > 0. With α = 0.832, β₀ = 3.9e−5 > η = 1.17e−5. I checked that NO step needs β₀ ≤ η or b_i ≤ η:
  the b_i enter only additively (ρ, M₁'s 9b₁, M₄'s b₂+b₃/2, 2b₃, 169(b₁+b₂), D(v)), every per-root bound is affine and valid for any b_i, and the averages (2.6) use |C| ≥ Δ² (side condition 2ε+β₀ ≤ 2).
- λ_C (|C| ≤ (3+λ_C)Δ²) uses a max-degree root with ε directly (η₀ = ε^{1/3}); independent of ζ.
- Side conditions at ε = 1e−36: ε ≤ 1/60, ζ ≤ 1/20, η ≤ 1/60, 3.5ε′+1.4ζ ≤ 0.2η, λ_C ≤ 0.1, 2ε+β₀ ≤ 2, θ-condition 0.737, ρ ≤ 0.01: all hold (v_budget_alpha.log).
A2. My budget (same formulas as v_budget.py, conservative M₄ weight 1/2+η): ε₀ = 10^−35.3559 at α = 0.832 (α = 0.80: −36.31; 0.82: −35.56; 0.84: −35.46; 0.86: −37.37).
    Bound at ε = 1e−36: −0.2413; at 1e−37: −0.5277. Negative on the whole grid ε ∈ [1e−81, 1e−36]. The author's −0.241 / 10^−35.36 reproduced.
A3. NEW sensitivity: at α = 2/3 the DS constants were irrelevant (×10⁶ moved ε₀ by 0.001 orders). At α = 0.832 they are load-bearing:
    1e−36 survives only if the DS step-3 constant (44) is ≤ 2.79×44 ≈ 123. (×3 gives +0.028 at 1e−36; re-optimising α then gives 10^−35.83, still better than 1e−36.)
    So I re-derived DS step 3 carefully at t = 3 (max root, j = J): Σ_{C₀}(Δ − deg_H) ≤ |C₀|(Δ−j) [≈ 6ε] + Δ(Δ+1) for A_{≤1} [≤ 2ε, Δ ≥ 1/(2ε)]
    + Σ_{A₂}(j − deg_H) ≤ j·jΔ′ − Σ_{A′}m ≤ jΔ′² + jΔ′ − (W₃ − W(A*) − 16εΔ³) [≤ 21ε, using W₃ ≥ jΔ′²−εΔ³, W(A*) ≤ 2εΔ³ and step 2]
    + Σ_{A′, w ≥ j/4}(j − m − q) ≤ (4/j)Σ(j−m−q)w ≤ 8ε (S2). Total ≈ 37ε ≤ 44ε (Neon E934-6 got 41.2ε).
    Step 2 (Σ_{A′}(w−m) ≤ 8δ_q + 16δ_e ≤ 16εΔ³) re-derived: 4Q̂ ≥ (x−m)(j−n) in both cases y ≥ j/4 and y < j/4, edge term shared by 2 endpoints ⇒ 16.
    Step 5 gives ≈ 540εΔ² ≤ 2000εΔ² (its effect is negligible either way). So the 44 holds with margin ≈ 2.8×; the constant is fine.
Verdict A: **VERIFIED.** ω(L(G)³) ≤ (3/2 − 10⁻³⁶)Δ³ follows from the verified chain with ζ = ε^0.832 (threshold 10^−35.36; 10⁻³⁶ quoted with margin −0.241).
Caveat: unlike 10⁻⁴⁴, this value relies on the hand-derived DS step-3 constant (re-derived here, ≈37ε vs 44ε allowed, break-even 123ε).

## B. GEN_T §1–§2 formal Krein claims for t ≥ 3: VERIFIED (as asymptotic statements about the formal array; machine-checked t = 3…12)
v_gent.py builds the formal array {Δ,Δ−1,…,Δ−1;1,…,1,Δ/2}, computes all eigenvalues (mpmath eigsy, 120–600 digits), cosine sequences, multiplicities and the Krein numbers
q^k_ss = (m_s²/n)Σ_d k_d u_s(d)² u_k(d) DIRECTLY (not via the author's walk formula), and evaluates Σ_k m_k q^k_ss h(θ_k/Δ) at Δ = 2⁶⁰ and 2⁸⁰.
- Prop. 1 moments Φ_t(u^p) = 4^{2t−1−p} (p ≤ t) and 2^{2t−1} + (−1)^{t+1}2^{3t−2}(−1/2)^p (p ≥ t+1), p = 0…t+3: max rel. error ≤ 1.5e−16 (t = 3…12).
  (A first t = 11, 12 run at 120 digits failed from precision loss, k_d ~ Δ^t; at 600 digits it agrees: errors 1.4e−16 (Δ = 2⁶⁰) and 1.3e−22 (Δ = 2⁸⁰).)
- μ(Δ) → 2^{2t−1}, μ(−Δ/2) → (−1)^{t+1}2^{3t−2}, m_s/2^{2t−1} → 1: confirmed t = 3…8. For even t, μ_s < 0, so q^s_ss < 0 (direct Krein violation in the limit).
- Thm 4: h_t = (1−u)(1+u)^{t−2}(u−1/4)² ≥ 0 on [−1,1] (product of nonnegative factors); Φ_t(h_t) = −9·4^{t−2} exactly for t = 3…12 (−36, −144, …, −9437184).
  Even t: Φ_t(u^t(1−u)) = −6·4^{t−2} (t = 4, 6, 8).
- Cor. 2/3 by hand from Prop. 1: for deg ≤ t, Φ_t(h) = 4^{2t−1}h(1/4) ≥ 0; the p = t+1 moment exceeds 4^{2t−1}4^{−(t+1)} by 2^{2t−4}(8+2−1) = 9·4^{t−2}, so Φ_t(h) = 4^{2t−1}h(1/4) + 9·4^{t−2}L.
  Hence the minimal degree of a failing nonnegative test is exactly t+1 (degree ≤ t never fails; h_t has degree t+1). h_t(1/4) = 0, L = −1 ⇒ −9·4^{t−2}. ✔
- §2 per-root formal values: a_h = 1/3 + (2/3)(−1/2)^h, x(h) = 6(−1/2)^h, S_j = 36·4^{−j} (j ≤ t), S_{t+1} = 90·4^{−t}: confirmed t = 3…8 at Δ = 2³⁰ (errors ≤ 1e−7, consistent with O(1/Δ)),
  both with the x-formula and with the exact G_ψ. V(h) ∝ Φ_t checked by hand (ratio 144·4^{−2t} on both the h(1/4) and the leading-coefficient terms).
Caveats for B:
- "Krein fails for every t ≥ 3" is a LIMIT statement (Δ → ∞). At finite Δ it can hold: t = 3, Φ_Δ(h₃) = +3.72 at Δ = 8, −1.45 at Δ = 16, −13.0 at Δ = 32, −23.0 at Δ = 64. The wording should say "for all sufficiently large Δ".
- For general t the proof of Prop. 1 is the 2-state-chain sketch; I machine-checked t ≤ 12, not all t. The sketch is sound in outline (I did not write it out in full).
- §4 (stability chain for t ≥ 4) is a plan, as the author says; nothing beyond t = 3 is proved as a bound.
