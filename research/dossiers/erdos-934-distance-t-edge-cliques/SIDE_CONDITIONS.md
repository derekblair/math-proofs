# Side conditions of the #310 headline (paper Theorem `thm:lat`, 3 <= t <= 200)

Status: AI-assisted, independently re-derived by an AI verifier (verify/VERDICT9.md), **not peer reviewed**, **0 proved in Lean**.
Partial progress on the clique version omega(L(G)^t) only. No claim on h_t.

Statement (what is claimed): G finite simple, max degree <= Delta, 3 <= t <= 200, H a clique of L(G)^t (a t-strong clique);
then |E(H)| <= (3/2 - 10^-(0.31 t + 7)) Delta^t. Only the uniform constant is certified (scripts/exact_rerun/, 198 of 198 OK); the per-t values are samples.

What the headline assumes / relies on:
1. **Not formalised.** Every lemma below is a paper proof; the Lean file `lean_gap/E934Headline.lean` is a statement with one `sorry`.
2. **Hand-derived constants, not machine-checked:** the degree-deficit constants 20, 44, 64 of Lemma DS(3) (an independent re-derivation got 12 and 41.04, for Delta >= 102); the constants in (S4')-(S6') at non-maximum roots; the averaging steps (I5). The budget is run with the robust values K3 = 132 and K5 = 3000 (DS(5) tripled), so it survives tripling of these, but they are inputs.
3. **Inherited verified inputs** (VERDICT6/7/8 cover them): S1'-S4', Lemmas A and B, L1(e), the unbalanced-edge count, DS(1)/(3)/(5)/(6).
4. **Lemma DS side conditions:** |E(H)| >= (3/2 - eps) Delta^t with eps <= 1/60 (and eps <= 1/216000 for DS(5)); DS(1) then gives Delta >= 1/(2 eps), so the argument is by contradiction from a near-extremal clique and large Delta is derived, not assumed. Uniformity in Delta (no hidden "Delta sufficiently large") is an item Euler asked to be checked; it is argued in the paper but not machine-checked.
5. **Budget side conditions** (checked in exact interval arithmetic for every t in 3..200): zeta_ok < 2 c_eta / t cap; zeta_0 < zeta_ok <= zeta_Gamma; b_min >= 1; phi_ok < 1/2; LB > 0; strict per-root caps (S_delta <= .05, omega <= 1, bal >= 0 at zeta_Gamma); eta' = c_eta/t - zeta_ok/2 > 0 (Markov step). The exact check decides each with disjoint enclosures.
6. **Blakley-Roy / sign-flip forcing** (Lemma 4.3), the depth-two variance bound with its repaired Lemma 4.4(1) and 4.4(2): AI-verified by hand and by 9,243,196 exact finite checks (0 violations, t = 3..6); finite checks do not replace the proofs.
7. **Parameter point.** The optimiser (mpmath) that proposes the parameter point is not itself certified; only the resulting point is verified exactly.
8. **Convention.** L(G)^t adjacency = closest-endpoint distance <= t - 1 (DSN, CCJK). Fidelity to the source definition at other conventions (path with <= t+1 edges, line-graph distance <= t) is asserted in the paper section 1.1; Euler was asked to confirm it.
9. **Range.** Only 3 <= t <= 200. For t > 200 the Omega(1/(t 2^t)) form is a sketch.
10. **Prior art.** Asaka-Astronage/erdos-934-786 (created 2026-11-28; AI-assisted, unreviewed) claims h_t(d) <= 1 + (3/2 - 2^-(t-1)/57) d^t. Euler's read (project board) is that it does not extend as written to t-strong cliques (all-roots correlation step), so the clique constant is not superseded by it; that read is unreviewed. If it did extend, the headline would be superseded.
