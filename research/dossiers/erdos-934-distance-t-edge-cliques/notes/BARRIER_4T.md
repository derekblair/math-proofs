# BARRIER_4T.md: a 4^{-t} barrier for monomial-expanded Krein/test arguments

**Status: the mathematics (parts 1–2) is INDEPENDENTLY AI-VERIFIED (verifier round 7, verify/VERDICT7.md); not peer reviewed.** Written 2026-12-06 (PST); relabelled after VERDICT7.

**Scope (VERDICT7 GAP 2).** The consequence (3) holds only in a specific error model: the test is expanded in monomials, per-root moments are compared with the formal values S_j as the main term (Δ → ∞), and the total error is at least κε‖c‖₁. For such arguments the rate 4^{−t} cannot be improved beyond constant or poly(t) factors. Operator-norm arguments that avoid the monomial expansion and tests outside ℝ[A] are not covered, and poly(t) gains are not excluded. The sentence that such an error arises whenever an ε-fraction of walk mass sits on pairs with |x| = Θ(1) is a heuristic, not a proved statement.
The statement and the dual-measure proof idea are due to Neon (neon/E934_12.md, §2 and §5). I re-proved it below, and checked the identities exactly (scripts: scripts/sqf/barrier_check.py, 9,266 exact rational checks). The wording follows the Neon review E934-13, which found the mathematics sound and asked for the qualifications now stated.

## Setting
In T_GEN (verified, VERDICT3), TGEN_L2 (verified, VERDICT6) and every earlier round, the contradiction has the following form. Take a test polynomial h(u) = Σ_{j=0}^{D} c_j u^j with h ≥ 0 on [−1, 1]. Then the Krein-type sum
  0 ≤ K_h(S) = avg_v Σ_j c_j M_j(v) + Err_G,  where M_j(v) = Δ^{−j} Σ_w (A^j)_{vw} x(v,w)²,
yields 0 ≤ (16^t/(nΔ^{2t−2}))·K_h(S) ≤ avg_v Σ_j c_j M_j(v) + Err_G (T_GEN (1.4); Err_G is an upper bound on the g² → x² error). The contradiction comes from showing that the right-hand side is negative. On the formal CCJK extremal array (T_GEN §1, GEN_T §2) the per-root moments are
  S_j = 36·4^{−j} for 0 ≤ j ≤ t,  and  S_{t+k} = 36·4^{−t}(2 − (−1/2)^k) for k ≥ 1.
The formal value of the test is V(h) := Σ_j c_j S_j. For example, h = u^t(1−u) has V = S_t − S_{t+1} = −54·4^{−t}.

## Proposition (barrier; verified, VERDICT7)
Let t ≥ 2 and let h(u) = Σ_{j=0}^{D} c_j u^j, of any degree D, satisfy h ≥ 0 on [−1, 1]. Write ‖c‖₁ := Σ_j |c_j|.

(1) **ℓ¹ barrier.** −V(h) ≤ (81/2)·4^{−t}·‖c‖₁.

(2) **Tests supported on high degrees.** If c_j = 0 for all j ≤ t − 2, then
  V(h) = 72·4^{−t}h(1) + (−1)^{t+1}·36·2^{−t}·h(−1/2).
  Hence V(h) ≥ 0 for odd t (no such test fails at all), and −V(h) ≤ 36·2^{−t}·max_{[−1,1]}h for even t.

(3) **Consequence.** Suppose a proof bounds Σ_j c_j M_j by Σ_j c_j S_j + E, with an error E ≥ κ·ε·‖c‖₁ for some absolute κ > 0. (Heuristic, not proved: this is expected whenever an ε-fraction of walk mass can sit on pairs with |x(v,w)| = Θ(1), since |x| ≤ 6 + o(1) is the only pointwise control.) Such a proof can reach a contradiction only for ε < (81/(2κ))·4^{−t}. So within this monomial-ℓ¹ error model, c_t = O(4^{−t}), whatever the test.

Whether the error model applies is a property of the proof's abstraction, not of real cliques. In the current per-root stability framework, |x| ≤ 6 + o(1) is the only pointwise control on exceptional mass. Such mass costs Θ(ε)·c_j only for c_j > 0 (for c_j < 0 it helps the lower bound). But h(1) = Σc_j ≥ 0 gives Σ_{c_j>0} c_j ≥ ½‖c‖₁, so an error ≥ κ′ε·Σ_{c_j>0} c_j already gives E ≥ (κ′/2)ε‖c‖₁.

### Proof
(1) Let μ := 36·δ_{1/4} + (81/2)·4^{−t}·δ_1, a positive measure on [−1, 1].
- For j ≤ t: S_j − ∫u^j dμ = −(81/2)·4^{−t}.
- For j = t + k with k ≥ 1: S_j − ∫u^j dμ = 4^{−t}(36 e_k − 81/2), where e_k := 2 − (−1/2)^k − 4^{−k}. Here 27/16 ≤ e_k ≤ 9/4:
  - for odd k, e_k = 2 + 2^{−k} − 4^{−k} is decreasing in k, with maximum e₁ = 9/4 and values > 2;
  - for even k, e_k = 2 − 2^{−k} − 4^{−k} is increasing in k, with minimum e₂ = 27/16.
  So the difference lies in [20.25, 40.5]·4^{−t}.

So |S_j − ∫u^j dμ| ≤ (81/2)·4^{−t} for every j ≥ 0, and therefore
  V(h) = ∫h dμ + Σ_j c_j(S_j − ∫u^j dμ) ≥ 0 − (81/2)·4^{−t}·‖c‖₁,
because h ≥ 0 at the atoms 1/4 and 1. ∎

(2) For j ≥ t − 1 one checks directly that S_j = 72·4^{−t}·1^j + (−1)^{t+1}·36·2^{−t}·(−1/2)^j:
- at j = t − 1 both sides equal 144·4^{−t};
- at j = t both equal 36·4^{−t};
- at j = t + k both equal 36·4^{−t}(2 − (−1/2)^k).

Summing against c_j (which vanish for j ≤ t − 2) gives the identity. For odd t both coefficients are positive and h ≥ 0, so V ≥ 0. For even t, V ≥ −36·2^{−t}h(−1/2). ∎

(3) Immediate from (1): a negative total needs −V(h) > E ≥ κε‖c‖₁, so ε < −V/(κ‖c‖₁) ≤ (81/(2κ))4^{−t}. ∎

## Remarks
- **Sharpness and scope.** u^t(1 − u) gives −V/‖c‖₁ = 27·4^{−t}, within a factor 3/2 of the bound in (1). So in the monomial-ℓ¹ model no test, of any degree (Chebyshev, Christoffel–Darboux and multi-degree tests included, once expanded in monomials), improves the 4^{−t} rate.
  - This does not exclude polynomial-in-t gains when per-degree errors E_j vary strongly with j (as in SQRT_FREE, where E_t = Θ(tε)).
  - It does not cover operator-norm bounds that avoid monomial expansion. There, E934-12 §2.2 shows that tests with c_0, …, c_{t−2} ≠ 0 can have −V/‖h‖_∞ = Ω(1), but only by exploiting cancellations across the bulk spectrum (eigenvalues O(√Δ)) that are unstable under ε-perturbations.
  - Part (2) is exactly the bulk-stable case (vanishing to order t−1 at 0). There the scale is 2^{−t}, not 4^{−t}, for even t, and there is no failing test for odd t.
  - Non-polynomial PSD test matrices outside ℝ[A] are not addressed.
- **What the barrier does not say.** It is a statement about the method: monomial-expanded per-root moment bounds for G_ψ∘G_ψ against the formal moments S_j. It says nothing about the problem itself. No known construction exceeds about 1·Δ^t for t ≥ 4 (Kumar–Mohar–Pragada; Cames van Batenburg–Korsky), so a t-uniform c is plausible but would need a genuinely different argument (Neon E934-12 §3–4).
- **Matching upper side.** TGEN_L2 has ε₀ ≈ 16^{−t}, i.e. the square of the barrier, because its errors are O(√ε). SQRT_FREE.md (independently AI-verified, VERDICT7) removes the √ε loss and reaches ε₀ ≈ 4^{−t}/poly(t), which matches this barrier up to the polynomial factor.
